import Lean
import P196.Direct196Overflow.BThirteenNineNineReturn
import P196.Direct196Overflow.BSixFourteenFourteenReturn

/-!
Source-only actual [13,9,11] return with arbitrary fourth coefficient.
Root supplied the proposed ancestry, boundary observations and the warning
to retain source-fourth9. This module formalizes that contribution using
the exact accepted1399/61414 utility APIs. No generic utility proof is copied.
The raw neutral-nine alternatives remain [6,9,15] and [6,14,15] until the
accepted actual69 third bound removes the first on the SAME selected row.
The complete fourth-column ports include the D=9, low4=1, far4=0 local corner;
no assertion D<=8 is made. No occurrence claim follows from that local corner.
New native acceptance remains a separate Root-owned action.
-/
namespace Direct196Overflow.BThirteenNineElevenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_two prefix_three prefix_four image_three actual_width_five_three)
open Actual196FourteenSourceEighteenZeroReturn
  (forward_head_gt_ten_nongrowing actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


open Lean in
macro "accepted13911NgCellLemma" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.ng_cell))

open Lean in
macro "accepted13911NineFork" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.ng_0_1_9))

open Lean in
macro "accepted13911InverseAt" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_inverse_at))

open Lean in
macro "accepted13911NextCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_next_cut))

open Lean in
macro "accepted13911FourthPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.fourth_ports))


/-- Complete physical inverse before the actual69 exclusion. The second
column has both neutral-nine sources. The third output11 has its unique
non-nine inverse at each of the two resulting low ports. -/
private theorem nongrowing_thirteen_nine_eleven_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[13,9,11]) :
    carry q 1=0 ∧ carry q (K-1)=1 ∧ carry q (K-2)=1 ∧
    ((wordPrefix q 3=[6,9,15] ∧ carry q 2=0 ∧
      carry q 3=1 ∧ carry q (K-3)=1) ∨
     (wordPrefix q 3=[6,14,15] ∧ carry q 2=1 ∧
      carry q 3=1 ∧ carry q (K-3)=0)) := by
  have y0 : nextColumns q K 0=13 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=11 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨raw0,rawFar1,rawLow1⟩ := accepted13911InverseAt q K 0 13 0 0 ha
    (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=6 := by simpa using raw0
  have low1 : carry q 1=0 := by simpa using rawLow1
  have far1 : carry q (K-1)=1 := by simpa using rawFar1
  have cell1 := accepted13911NgCellLemma q K 1 0 1 9
    ha (by omega) zero low1 far1 y1
  rcases accepted13911NineFork (q 1) (carry q 2) (carry q (K-2)) cell1 with
    ⟨q1,low2,far2⟩ | ⟨q1,low2,far2⟩
  · obtain ⟨raw2,rawFar3,rawLow3⟩ := accepted13911InverseAt q K 2 11 0 1 ha
      (by omega) zero low2 far2 y2
      (by decide) (by decide) (by decide) (by decide)
    have q2 : q 2=15 := by simpa using raw2
    have low3 : carry q 3=1 := by simpa using rawLow3
    have far3 : carry q (K-3)=1 := by simpa using rawFar3
    have source : wordPrefix q 3=[6,9,15] := by rw [prefix_three,q0,q1,q2]
    exact ⟨low1,far1,far2,Or.inl ⟨source,low2,low3,far3⟩⟩
  · obtain ⟨raw2,rawFar3,rawLow3⟩ := accepted13911InverseAt q K 2 11 1 1 ha
      (by omega) zero low2 far2 y2
      (by decide) (by decide) (by decide) (by decide)
    have q2 : q 2=15 := by simpa using raw2
    have low3 : carry q 3=1 := by simpa using rawLow3
    have far3 : carry q (K-3)=0 := by simpa using rawFar3
    have source : wordPrefix q 3=[6,14,15] := by rw [prefix_three,q0,q1,q2]
    exact ⟨low1,far1,far2,Or.inr ⟨source,low2,low3,far3⟩⟩


def ThirteenNineElevenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,11] ∧ 7≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 7≤R ∧ 3≤t-1 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    NoOverflow [13,9,11,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    wordPrefix (columnSum r R) 3=[6,14,15] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    l<2 ∧ c<2 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 1 ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧
    columnSum d n 3=(columnSum r R 3+1)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩

/-- A width-four entry suffices. The actualfour predecessor API selects r
once; the accepted69 bound is applied to that SAME canonical r only in the
rejected neutral-nine branch. The fourth coefficient remains unrestricted. -/
theorem previous_thirteen_nine_eleven
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,9,11]) :
    ThirteenNineElevenEarlierAt t n d := by
  have h0 : columnSum d n 0=13 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=11 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
      rcases (show n=4 ∨ n=5 by omega) with n4 | n5
      · have reflected := ad.2.2.2.1 1 (by omega)
        rw [show n-1-1=2 by omega,h1,h2] at reflected
        omega
      · have center := ad.2.2.2.2 2 (by omega) (by omega)
        rw [h2] at center
        omega
  have head4 : wordPrefix (columnSum d n) 4=[13,9,11,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  obtain ⟨r,R,canR,width,next,mapR,zero,noOverflow⟩ :=
    actual_nongrowing_four_relation t n 13 9 11 (columnSum d n 3) d
      (by omega) can head4
      (by
        intro q K ha _fit image
        have first : nextColumns q K 0=13 :=
          congrArg (fun xs : List Nat => xs.getD 0 0) image
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  have roomR6 : 6≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨low1,far1,far2,choices⟩ :=
    nongrowing_thirteen_nine_eleven_ports q R adR (by omega) zero image
  have retained : wordPrefix q 3=[6,14,15] ∧ carry q 2=1 ∧
      carry q 3=1 ∧ carry q (R-3)=0 := by
    rcases choices with ⟨source,low2,low3,far3⟩ | live
    · have q0 : q 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) source
      have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
      have q2 : q 2=15 := congrArg (fun xs : List Nat => xs.getD 2 0) source
      have pair : wordPrefix q 2=[6,9] := by rw [prefix_two,q0,q1]
      have bound := BSixNineThirdBound.actual_six_nine_third_le_thirteen
        (t-1) R r (by omega) canR pair
      change q 2≤13 at bound
      omega
    · exact live
  obtain ⟨source,low2,low3,far3⟩ := retained
  have roomR7 : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · have index : R-3=3 := by omega
      have clash := far3
      rw [index,low3] at clash
      omega
  have room7 : 7≤n := by omega
  have priorClock := actual_width_five_three (t-1) R r (by omega) canR
  have clock : 4≤t := by omega
  have cut1 := accepted13911NextCut q R 0 0 1 zero low1 far1
  have cut2 := accepted13911NextCut q R 1 1 1 zero low2 far2
  have cut3 := accepted13911NextCut q R 2 1 0 zero low3 far3
  obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
    accepted13911FourthPorts q R 1 adR (by omega) low3
  have reverse : SevenColumn.carry (q 3) c=0 := reverseRaw.trans far3
  have emission : columnSum d n 3=(q 3+1)%10+(q 3+c)%10 := by
    have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
    rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
    exact h
  have cut4 := accepted13911NextCut q R 3 l c zero low4 far4
  exact ⟨can,head,room7,clock,r,R,l,c,canR,adR,width,roomR7,priorClock,
    next,mapR,zero,noOverflow,source,low1,far1,low2,far2,low3,far3,
    cut1,cut2,cut3,lbit,cbit,low4,far4,forward,reverse,emission,cut4⟩

#print axioms Direct196Overflow.BThirteenNineElevenReturn.previous_thirteen_nine_eleven
#print axioms Direct196Overflow.BThirteenNineElevenReturn.ThirteenNineElevenEarlierAt

end Direct196Overflow.BThirteenNineElevenReturn
