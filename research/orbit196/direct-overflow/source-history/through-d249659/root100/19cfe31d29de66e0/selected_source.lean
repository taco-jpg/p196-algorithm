import Lean
import P196.Direct196Overflow.BSevenElevenTightening
import P196.Direct196Overflow.BFifteenTwelveNineReturn
import P196.Direct196Overflow.BFifteenTwelveThirdGap

/-! SOURCE_ONLY_UNCOMPILED. The two remaining actual [6,9] upper edges.
The accepted [15,3] bound and [15,12] gap are consumed on the SAME selected
predecessor. The resulting 7168 row has a growing 16189 predecessor with
physical low ports111 and far ports100. These differ from the 7169 ports.
The existing complete 1618 return is appended to that same row.
Current widths8, and width9 in the third-eleven case, are removed by the
existing canonical central parity. No fourth-column or age premise is added.
Nine private utilities are referenced directly from accepted15129
sourcebbc4828a through official Lean private-name aliases. No utility
proof is copied or replayed. No native or transition query.
-/
namespace Direct196Overflow.BSixNineEdgeReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceEighteenZeroReturn
  (forward_head_gt_ten_nongrowing)
open Actual196FourteenSourceNineReturnSlice
  (prefix_two prefix_three prefix_four image_three image_four
   growing_four_frame actual_width_five_three nongrowing_prefix)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open Lean in
macro "acceptedEdgeSixNineNongrowingProfile" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixNineThirdBound
    `Direct196Overflow.BSixNineThirdBound.six_nine_nongrowing_profile))

open Lean in
macro "acceptedEdgeNgCell" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.NgCell))

open Lean in
macro "acceptedEdgeNgCellLemma" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.ng_cell))

open Lean in
macro "acceptedEdgeGrowingEmission" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.growing_emission))

open Lean in
macro "acceptedEdgeActualWidthAtLeastThree" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.actual_width_at_least_three))

open Lean in
macro "acceptedEdgeActualRoomFiveOfThree" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.actual_room_five_of_three))

open Lean in
macro "acceptedEdgeNongrowingNextCut" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.nongrowing_next_cut))

open Lean in
macro "acceptedEdgeGrowingNextCut" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.growing_next_cut))

open Lean in
macro "acceptedEdgeNgOldInverse" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.ng_old_inverse))

open Lean in
macro "acceptedEdgeActualRoomSixThirdNine" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.actual_room_six_third_nine))


/-- The output-eight edge has physical far ports100, not the output-nine
family's free third port. Each quotient is exposed before the next cell. -/
private theorem seven_sixteen_eight_scalar
    (A B a z f : Nat)
    (_hA : A≤18) (_hB : B≤18) (_ha : a≤1) (_hz : z≤1) (_hf : f≤1)
    (emit1 : 16=(A+1)%10+(16+a)%10)
    (back1 : a=(A+z)/10)
    (emit2 : 8=(B+(A+1)/10)%10+(A+z)%10)
    (back2 : z=(B+f)/10) :
    A=18 ∧ a=1 ∧ B=9 ∧ z=0 ∧ f=0 := by
  have firstMod : (16+a)%10=6+a := by omega
  rw [firstMod] at emit1
  have digitBound : (A+1)%10<10 := Nat.mod_lt _ (by decide)
  have a1 : a=1 := by omega
  rw [a1] at emit1 back1
  have choices : A=8 ∨ A=18 := by omega
  have A18 : A=18 := by
    rcases choices with A8 | A18
    · have small : (A+z)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · exact A18
  rw [A18] at emit2
  change 8=(B+1)%10+(18+z)%10 at emit2
  have secondMod : (18+z)%10=8+z := by omega
  rw [secondMod] at emit2
  have z0 : z=0 := by omega
  rw [z0] at emit2 back2
  have B9 : B=9 := by omega
  have f0 : f=0 := by rw [B9] at back2; omega
  exact ⟨A18,a1,B9,z0,f0⟩

private theorem ng_one_zero_seventeen_plus
    (x a b v : Nat) (_vbit : v<2)
    (h : acceptedEdgeNgCell x 1 0 (17+v) a b) :
    x=8 ∧ a=0 ∧ b=v := by
  obtain ⟨_hx,_ha,_hb,_low,_high,_balance⟩ := h
  omega

private theorem ng_zero_zero_high_input
    (x y a b : Nat) (_large : 9≤x) (h : acceptedEdgeNgCell x 0 0 y a b) :
    x=9 ∧ y=18 ∧ a=0 ∧ b=0 := by
  obtain ⟨_hx,_ha,_hb,_low,_high,_balance⟩ := h
  omega

private theorem growing_seven_sixteen_eight_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 3=[7,16,8]) :
    wordPrefix q 3=[16,18,9] ∧
    carry q 1=1 ∧ carry q (K-1)=1 ∧
    carry q 2=1 ∧ carry q (K-2)=0 ∧
    carry q 3=1 ∧ carry q (K-3)=0 := by
  have y0 : nextColumns q K 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have image4 : wordPrefix (nextColumns q K) 4=[7,16,8,nextColumns q K 3] := by
    rw [prefix_four,y0,y1,y2]
  obtain ⟨q0,_tail⟩ := growing_four_frame 7 16 8 (nextColumns q K 3)
    (by decide) (by decide) q K ha room one image4
  change q 0=16 at q0
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let a := carry q (K-1)
  let z := carry q (K-2)
  let f := carry q (K-3)
  have abit : a≤1 := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have zbit : z≤1 := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
  have fbit : f≤1 := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
  have emit1 : 16=(q 1+1)%10+(16+a)%10 := by
    have h := acceptedEdgeGrowingEmission q K 1 ha (by decide) (by omega) one
    rw [y1,low1,q0] at h
    exact h
  have back1 : a=(q 1+z)/10 := by
    have h := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
    rw [show K-1-1=K-2 by omega] at h
    exact h
  have low2raw : carry q 2=(q 1+1)/10 := by
    change (q 1+carry q 1)/10=(q 1+1)/10
    rw [low1]
  have emit2 : 8=(q 2+(q 1+1)/10)%10+(q 1+z)%10 := by
    have h := acceptedEdgeGrowingEmission q K 2 ha (by decide) (by omega) one
    rw [y2,low2raw] at h
    exact h
  have back2 : z=(q 2+f)/10 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega] at h
    exact h
  obtain ⟨q1,far1,q2,far2,far3⟩ := seven_sixteen_eight_scalar
    (q 1) (q 2) a z f (ha.2.2.1 1 (by omega)) (ha.2.2.1 2 (by omega))
    abit zbit fbit emit1 back1 emit2 back2
  have low2 : carry q 2=1 := by rw [low2raw,q1]
  have low3 : carry q 3=1 := by change (q 2+carry q 2)/10=1; rw [q2,low2]
  have source : wordPrefix q 3=[16,18,9] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_fifteen_twelve_edge_ports
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (room : 3≤K)
    (vbit : v<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[15,12,17+v]) :
    wordPrefix q 3=[7,16,8] ∧
    carry q 1=0 ∧ carry q (K-1)=1 ∧
    carry q 2=1 ∧ carry q (K-2)=0 ∧
    carry q 3=0 ∧ carry q (K-3)=v := by
  have y0 : nextColumns q K 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=17+v := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have c0 := acceptedEdgeNgCellLemma q K 0 0 0 15 ha (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨h0,hf1,hl1⟩ := acceptedEdgeNgOldInverse
    (q 0) 0 0 15 (carry q 1) (carry q (K-1)) c0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=7 := by simpa using h0
  have low1 : carry q 1=0 := hl1
  have far1 : carry q (K-1)=1 := by simpa using hf1
  have c1 := acceptedEdgeNgCellLemma q K 1 0 1 12 ha (by omega) zero low1 far1 y1
  obtain ⟨h1,hf2,hl2⟩ := acceptedEdgeNgOldInverse
    (q 1) 0 1 12 (carry q 2) (carry q (K-2)) c1
    (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=16 := by simpa using h1
  have low2 : carry q 2=1 := hl2
  have far2 : carry q (K-2)=0 := by simpa using hf2
  have c2 := acceptedEdgeNgCellLemma q K 2 1 0 (17+v) ha (by omega) zero low2 far2 y2
  obtain ⟨q2,low3,far3⟩ := ng_one_zero_seventeen_plus
    (q 2) (carry q 3) (carry q (K-3)) v vbit c2
  have source : wordPrefix q 3=[7,16,8] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem growing_six_nine_edge_parameters
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 3=[6,9,11+v]) :
    ∃ p z f : Nat,p<2 ∧ z<2 ∧ f<2 ∧ q 0=15 ∧ q 1=3+9*p ∧
    carry q 1=1 ∧ carry q (K-1)=p ∧
    carry q 2=p ∧ carry q (K-2)=z ∧ carry q (K-3)=f ∧
    11+v=(q 2+p)%10+(3+9*p+z)%10 ∧ z=(q 2+f)/10 := by
  have y0 : nextColumns q K 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=11+v := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have image4 : wordPrefix (nextColumns q K) 4=[6,9,11+v,nextColumns q K 3] := by
    rw [prefix_four,y0,y1,y2]
  obtain ⟨q0,_tail⟩ := growing_four_frame 6 9 (11+v) (nextColumns q K 3)
    (by decide) (by decide) q K ha room one image4
  change q 0=15 at q0
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let p := carry q (K-1)
  let z := carry q (K-2)
  let f := carry q (K-3)
  have pbit : p<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    omega
  have zbit : z<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    omega
  have fbit : f<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    omega
  have emit1 : 9=SevenColumn.lowDigit (q 1) 1+SevenColumn.lowDigit 15 p := by
    have h := acceptedEdgeGrowingEmission q K 1 ha (by decide) (by omega) one
    rw [y1,low1,q0] at h
    exact h
  have back1 : SevenColumn.carry (q 1) z=p := by
    have h := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
    rw [show K-1-1=K-2 by omega] at h
    exact h.symm
  have outer : SevenColumn.carry (6+9) p=1 := by
    change (15+p)/10=1
    omega
  obtain ⟨q1,nextLow⟩ := growing_source_balance 6 3 1 (q 1) p z
    (by decide) (by decide) (by decide)
    (by have h:=ha.2.2.1 1 (by omega); omega) pbit zbit
    outer emit1 back1
  have low2 : carry q 2=p := by
    change (q 1+carry q 1)/10=p
    rw [low1]
    exact nextLow
  have emit2 : 11+v=(q 2+p)%10+(3+9*p+z)%10 := by
    have h := acceptedEdgeGrowingEmission q K 2 ha (by decide) (by omega) one
    rw [y2,low2,q1] at h
    exact h
  have back2 : z=(q 2+f)/10 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega] at h
    exact h
  exact ⟨p,z,f,pbit,zbit,fbit,q0,q1,low1,rfl,low2,rfl,rfl,emit2,back2⟩

/-- The first high port is forced by the accepted actual153 bound. The
physical reverse third port is then forced by the accepted actual1512 gap.
Both applications use the supplied actual row; no predecessor is selected. -/
private theorem actual_growing_six_nine_edge_ports
    (t R v : Nat) (r : Nat → Nat) (vbit : v<2)
    (canR : Canonical (orbit 196 t) r R)
    (adR : Admissible R (columnSum r R)) (roomR : 4≤R)
    (one : carry (columnSum r R) R=1)
    (image : wordPrefix (nextColumns (columnSum r R) R) 3=[6,9,11+v]) :
    ∃ f : Nat,f<2 ∧ 5≤R ∧ wordPrefix (columnSum r R) 3=[15,12,17+v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=f ∧
    SevenColumn.carry (17+v) f=1 := by
  let q := columnSum r R
  obtain ⟨p,z,f,pbit,zbit,fbit,q0,q1,low1,far1,low2,far2,far3,emit2,back2⟩ :=
    growing_six_nine_edge_parameters q R v adR roomR one image
  have qbound : q 2≤18 := adR.2.2.1 2 (by omega)
  have p1 : p=1 := by
    by_cases low : p=0
    · have pair : wordPrefix (columnSum r R) 2=[15,3] := by
        change wordPrefix q 2=[15,3]
        rw [prefix_two,q0,q1,low]
      have bound := BSevenElevenTightening.actual_fifteen_three_third_le_six
        t R r roomR canR pair
      have small : q 2≤6 := bound
      have eq := emit2
      simp only [low,Nat.mul_zero,Nat.add_zero] at eq
      have firstMod : q 2%10=q 2 := Nat.mod_eq_of_lt (by omega)
      have secondMod : (3+z)%10=3+z := Nat.mod_eq_of_lt (by omega)
      rw [firstMod,secondMod] at eq
      omega
    · omega
  have edgeEquation : 11+v=(q 2+1)%10+(12+z)%10 := by
    simpa only [p1,Nat.reduceMul,Nat.reduceAdd] using emit2
  have z1 : z=1 := by
    by_cases zero : z=0
    · have eq := edgeEquation
      have rev := back2
      simp only [zero,Nat.add_zero,Nat.reduceMod] at eq
      rw [zero] at rev
      have forced : q 2=8 ∧ v=0 := by constructor <;> omega
      have badHead : wordPrefix (columnSum r R) 3=[15,12,8] := by
        change wordPrefix q 3=[15,12,8]
        rw [prefix_three,q0,q1,p1,forced.1]
      have wide := acceptedEdgeActualRoomFiveOfThree
        t R 15 12 8 r canR badHead (by decide) (by decide)
      have gap := BFifteenTwelveThirdGap.actual_fifteen_twelve_third_gap
        t R 8 r wide canR badHead
      omega
    · omega
  have finalEquation : 11+v=(q 2+1)%10+3 := by
    simpa only [z1,Nat.reduceAdd,Nat.reduceMod] using edgeEquation
  have reverseHigh : 1=(q 2+f)/10 := by simpa only [z1] using back2
  have q2 : q 2=17+v := by
    rcases (show v=0 ∨ v=1 by omega) with v0 | v1
    · rw [v0] at finalEquation ⊢
      omega
    · rw [v1] at finalEquation ⊢
      omega
  have fixedLow2 : carry q 2=1 := low2.trans p1
  have low3 : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [q2,fixedLow2]
    omega
  have source : wordPrefix (columnSum r R) 3=[15,12,17+v] := by
    change wordPrefix q 3=[15,12,17+v]
    rw [prefix_three,q0,q1,p1,q2]
  have wide := acceptedEdgeActualRoomFiveOfThree
    t R 15 12 (17+v) r canR source (by omega) (by omega)
  have back : SevenColumn.carry (17+v) f=1 := by
    change (17+v+f)/10=1
    rw [q2] at reverseHigh
    exact reverseHigh.symm
  exact ⟨f,fbit,wide,source,low1,far1.trans p1,fixedLow2,far2.trans z1,
    low3,far3,back⟩

def SevenSixteenEightAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[7,16,8] ∧
  8≤n ∧ 5≤t ∧ 9≤columnSum d n 3 ∧ columnSum d n 3≤18 ∧
  (columnSum d n 3=9 → 9≤n) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 3=[16,18,9] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    columnSum r R 3≤9 ∧
    (columnSum r R 3=9 ↔ columnSum d n 3=9) ∧
    columnSum d n 3=(columnSum r R 3+1)%10+9 ∧
    actualState R (columnSum r R) 1=⟨1,1,1,7,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,8,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,0,9,true⟩ ∧
    BFifteenTwelveNineReturn.SixteenEighteenEarlierAt (t-1) R 1 r

def FifteenTwelveEdgeAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[15,12,17+v] ∧
  v<2 ∧ 8≤n ∧ 6≤t ∧ (v=0 → 9≤n ∧ columnSum d n 3=18) ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[7,16,8] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=v ∧
    (v=0 → columnSum r R 3=9 ∧ carry (columnSum r R) (R-4)=0) ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,v,-1,true⟩ ∧
    SevenSixteenEightAt (t-1) R r

def SixNineEdgeAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,9,11+v] ∧
  v<2 ∧ 9≤n ∧ 7≤t ∧ (v=0 → 10≤n ∧ columnSum d n 3=17) ∧
  (v=1 → 8≤columnSum d n 3) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    8≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ ∃ f : Nat,f<2 ∧
    wordPrefix (columnSum r R) 3=[15,12,17+v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=f ∧
    SevenColumn.carry (17+v) f=1 ∧
    (v=0 → columnSum r R 3=18 ∧ f=1) ∧
    actualState R (columnSum r R) 1=⟨1,1,1,6,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,1,3,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,f,Int.ofNat ((17+v+f)%10),true⟩ ∧
    FifteenTwelveEdgeAt (t-1) R v r

/-- The SAME growing16189 predecessor has far ports100. Reflection and
the existing central parity exclude its width-six corner. The complete
accepted1618 return is appended on that very predecessor. -/
theorem previous_seven_sixteen_eight
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[7,16,8]) :
    SevenSixteenEightAt t n d := by
  have h0 : columnSum d n 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  obtain ⟨r,R,canR,next,mapR,one,width⟩ :=
    Actual196FourteenSourceEighteenOneGrowing.actual_seven_high_growing_predecessor
      t n 16 d room can h0 h1 (Or.inr rfl)
  let q := columnSum r R
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  change carry q R=1 at one
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
    growing_seven_sixteen_eight_ports q R adR (by omega) one image
  have q0 : q 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have room6 : 6≤R := acceptedEdgeActualRoomSixThirdNine
    (t-1) R 16 18 r canR source (by decide) (by decide)
  have reverse3 : 0=(q 3+carry q (R-4))/10 := by
    have h := (folded_carry_transition q R 3 (by omega) adR.2.2.2.1).2
    rw [show R-1-3=R-4 by omega,far3] at h
    exact h
  have smallFourth : q 3≤9 := by omega
  have fourthEq : columnSum d n 3=(q 3+1)%10+9 := by
    have h := acceptedEdgeGrowingEmission q R 3 adR (by decide) (by omega) one
    have mapped : nextColumns q R 3=columnSum d n 3 := mapR 3 (by omega)
    rw [mapped,low3,far3,q2] at h
    exact h
  have fourthEquiv : q 3=9 ↔ columnSum d n 3=9 := by
    constructor
    · intro nine
      rw [nine] at fourthEq
      exact fourthEq
    · intro nine
      rw [nine] at fourthEq
      omega
  have room7 : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    have size : R=6 := by omega
    have reflected := adR.2.2.2.1 2 (by omega)
    rw [show R-1-2=3 by omega,q2] at reflected
    have imageNine : columnSum d n 3=9 := fourthEquiv.mp reflected.symm
    have center := ad.2.2.2.2 3 (by omega) (by omega)
    rw [imageNine] at center
    omega
  have imageNineRoom : columnSum d n 3=9 → 9≤n := by
    intro imageNine
    have sourceNine := fourthEquiv.mpr imageNine
    have room8 : 8≤R := by
      by_cases wide : 8≤R
      · exact wide
      have size : R=7 := by omega
      have center := adR.2.2.2.2 3 (by omega) (by omega)
      rw [sourceNine] at center
      omega
    omega
  have lowerFourth : 9≤columnSum d n 3 := by omega
  have upperFourth : columnSum d n 3≤18 := by
    have digit := Nat.mod_lt (q 3+1) (by decide : 0<10)
    omega
  have cut1 := acceptedEdgeGrowingNextCut q R 0 1 1 7 adR (by omega)
    one low1 far1 (by rw [q0])
  have cut2 := acceptedEdgeGrowingNextCut q R 1 1 0 8 adR (by omega)
    one low2 far2 (by rw [q1])
  have cut3 := acceptedEdgeGrowingNextCut q R 2 1 0 9 adR (by omega)
    one low3 far3 (by rw [q2])
  have oldHead : wordPrefix q 3=[16,18,9*1] := by simpa using source
  have older := BFifteenTwelveNineReturn.previous_sixteen_eighteen_zero_or_nine
    (t-1) R 1 r (by decide) canR oldHead
  have priorClock : 4≤t-1 := older.2.2.2.2.1
  exact ⟨can,head,by omega,by omega,lowerFourth,upperFourth,imageNineRoom,
    r,R,canR,adR,room7,width,next,mapR,one,source,
    low1,far1,low2,far2,low3,far3,smallFourth,fourthEquiv,fourthEq,
    cut1,cut2,cut3,older⟩

/-- Both current thirds17 and18 select the SAME nongrowing7168 row.
The third17 case then forces the same row's fourth9, its next far carry0,
and the current fourth18; the central-width consequence is retained. -/
theorem previous_fifteen_twelve_edge
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[15,12,17+v]) :
    FifteenTwelveEdgeAt t n v d := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have image := (image_three q R n d (by omega) mapR).trans head
  have first : nextColumns q R 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have zero : carry q R=0 := forward_head_gt_ten_nongrowing q R adR (by omega)
  have width : R=n := by simpa [nextWidth,zero] using next
  obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
    nongrowing_fifteen_twelve_edge_ports q R v adR (by omega) vbit zero image
  have older := previous_seven_sixteen_eight (t-1) R r (by omega) canR source
  have roomR : 8≤R := older.2.2.1
  have priorClock : 5≤t-1 := older.2.2.2.1
  have lowerFourth : 9≤q 3 := older.2.2.2.2.1
  have nineRoom : q 3=9 → 9≤R := older.2.2.2.2.2.2.1
  have zeroCase : v=0 →
      q 3=9 ∧ carry q (R-4)=0 ∧ columnSum d n 3=18 := by
    intro v0
    have farZero : carry q (R-3)=0 := far3.trans v0
    have mapped : nextColumns q R 3=columnSum d n 3 := mapR 3 (by omega)
    have cell := acceptedEdgeNgCellLemma q R 3 0 0 (columnSum d n 3)
      adR (by omega) zero low3 farZero mapped
    obtain ⟨r3,d3,_nextLow,nextFar⟩ := ng_zero_zero_high_input
      (q 3) (columnSum d n 3) (carry q 4) (carry q (R-4)) lowerFourth cell
    exact ⟨r3,nextFar,d3⟩
  have outerZero : v=0 → 9≤n ∧ columnSum d n 3=18 := by
    intro v0
    obtain ⟨r3,_nextFar,d3⟩ := zeroCase v0
    have wide := nineRoom r3
    exact ⟨by omega,d3⟩
  have innerZero : v=0 → q 3=9 ∧ carry q (R-4)=0 := by
    intro v0
    obtain ⟨r3,nextFar,_d3⟩ := zeroCase v0
    exact ⟨r3,nextFar⟩
  have cut1 := acceptedEdgeNongrowingNextCut q R 0 0 1 zero low1 far1
  have cut2 := acceptedEdgeNongrowingNextCut q R 1 1 0 zero low2 far2
  have cut3 := acceptedEdgeNongrowingNextCut q R 2 0 v zero low3 far3
  exact ⟨can,head,vbit,by omega,by omega,outerZero,
    r,R,canR,adR,width,roomR,next,mapR,zero,source,
    low1,far1,low2,far2,low3,far3,innerZero,cut1,cut2,cut3,older⟩

/-- The two actual [6,9] upper edges share a complete SAME-row history.
The third11 edge forces fourth17 and width at least10. The third12 edge
has fourth at least8. Neither branch is asserted to occur or to be empty. -/
theorem previous_six_nine_eleven_or_twelve
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,9,11+v]) :
    SixNineEdgeAt t n v d := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have room4 : 4≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  have one : carry q R=1 := by
    by_cases zero : carry q R=0
    · have width : R=n := by simpa [nextWidth,zero] using next
      have ng := nongrowing_prefix q R 3 [6,9,11+v] adR (by omega) zero image
      obtain ⟨C,source,bound⟩ := acceptedEdgeSixNineNongrowingProfile (11+v) _ ng
      have large : 12≤C := by
        by_cases high : 12≤C
        · exact high
        have low := bound (by omega)
        omega
      exact False.elim
        (Actual196TwoFourteenOuterAncestry.actual_three_four_high_impossible
          (t-1) R C r (by omega) large canR source)
    · have bounded := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
  have width : R+1=n := by simpa [nextWidth,one] using next
  obtain ⟨f,fbit,room5,source,low1,far1,low2,far2,low3,far3,back⟩ :=
    actual_growing_six_nine_edge_ports (t-1) R v r vbit canR adR room4 one image
  have older := previous_fifteen_twelve_edge (t-1) R v r vbit room5 canR source
  have roomR : 8≤R := older.2.2.2.1
  have priorClock : 6≤t-1 := older.2.2.2.2.1
  have zeroHistory : v=0 → 9≤R ∧ q 3=18 := older.2.2.2.2.2.1
  have q0 : q 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=17+v := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have fourthEq : columnSum d n 3=(q 3+1)%10+(17+v+f)%10 := by
    have h := acceptedEdgeGrowingEmission q R 3 adR (by decide) (by omega) one
    have mapped : nextColumns q R 3=columnSum d n 3 := mapR 3 (by omega)
    rw [mapped,low3,far3,q2] at h
    exact h
  have innerZero : v=0 → q 3=18 ∧ f=1 := by
    intro v0
    obtain ⟨_wide,d3⟩ := zeroHistory v0
    have finalBit := carry_bounded q R adR.2.2.1 (R-4) (Nat.sub_le R 4)
    have reverse3 : f=(q 3+carry q (R-4))/10 := by
      have h := (folded_carry_transition q R 3 (by omega) adR.2.2.2.1).2
      rw [show R-1-3=R-4 by omega,far3] at h
      exact h
    have f1 : f=1 := by rw [d3] at reverse3; omega
    exact ⟨d3,f1⟩
  have outerZero : v=0 → 10≤n ∧ columnSum d n 3=17 := by
    intro v0
    have wide := (zeroHistory v0).1
    obtain ⟨d3,f1⟩ := innerZero v0
    have eq := fourthEq
    rw [v0,d3,f1] at eq
    exact ⟨by omega,eq⟩
  have outerOne : v=1 → 8≤columnSum d n 3 := by
    intro v1
    have eq := fourthEq
    rw [v1] at eq
    have fixedMod : (17+1+f)%10=8+f := by omega
    rw [fixedMod] at eq
    omega
  have cut1 := acceptedEdgeGrowingNextCut q R 0 1 1 6 adR (by omega)
    one low1 far1 (by rw [q0])
  have cut2 := acceptedEdgeGrowingNextCut q R 1 1 1 3 adR (by omega)
    one low2 far2 (by rw [q1])
  have cut3 := acceptedEdgeGrowingNextCut q R 2 1 f ((17+v+f)%10) adR (by omega)
    one low3 far3 (by rw [q2])
  exact ⟨can,head,vbit,by omega,by omega,outerZero,outerOne,
    r,R,canR,adR,roomR,width,next,mapR,one,f,fbit,source,
    low1,far1,low2,far2,low3,far3,back,innerZero,cut1,cut2,cut3,older⟩

#print axioms Direct196Overflow.BSixNineEdgeReturn.previous_seven_sixteen_eight
#print axioms Direct196Overflow.BSixNineEdgeReturn.previous_fifteen_twelve_edge
#print axioms Direct196Overflow.BSixNineEdgeReturn.previous_six_nine_eleven_or_twelve
#print axioms Direct196Overflow.BSixNineEdgeReturn.SevenSixteenEightAt
#print axioms Direct196Overflow.BSixNineEdgeReturn.FifteenTwelveEdgeAt
#print axioms Direct196Overflow.BSixNineEdgeReturn.SixNineEdgeAt

end Direct196Overflow.BSixNineEdgeReturn
