import Lean
import P196.Direct196Overflow.BSixFourteenFourteenReturn
import P196.Direct196Overflow.BFifteenEightFamilyReturn

/-!
SOURCE_ONLY. Actual [6,14,15] incoming history with arbitrary fourth coefficient.
Root assigned the continuation of the SAME [6,14,15] row returned by13911.
The growing raw family is [15,8+9*a,7+9*j], not the old6+9*j family.
The retained [15,8,16] row has a SAME nongrowing [7,14,7] predecessor with
third far carry1. The accepted [15,8,15] entrance has third far carry0 and
is not applied here. The complete existing377 and7147 predicates are
retained on the supplied selected rows. All generic helper proofs are
referenced directly through accepted declarations; no helper proof is copied.
No native, transition query, provider replay or object restoration is claimed.
-/
namespace Direct196Overflow.BSixFourteenFifteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_two prefix_three prefix_four image_three image_four growing_four_frame
   nongrowing_prefix growing_actual_interior_balance actual_width_five_three
   actual_three_large_impossible short_forward_nongrowing
   forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


open Lean in
macro "accepted61415InverseAt" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.nongrowing_inverse_at))

open Lean in
macro "accepted61415NextCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.nongrowing_next_cut))

open Lean in
macro "accepted61415GrowingCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.growing_next_cut))

open Lean in
macro "accepted61415GrowingEmission" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.growing_emission))

open Lean in
macro "accepted61415FourthPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.fourth_ports))

open Lean in
macro "accepted61415SevenFourteenLower" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BFifteenEightFamilyReturn
    `Direct196Overflow.BFifteenEightFamilyReturn.seven_fourteen_growing_lower))

open Lean in
macro "accepted61415SevenFourteenPair" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BFifteenEightFamilyReturn
    `Direct196Overflow.BFifteenEightFamilyReturn.nongrowing_seven_fourteen_pair))

/-- Both bits remain in the physical non-nine inverse; the actual exclusions
are applied later to the same selected source. -/
private theorem nongrowing_fifteen_eight_seven_family_ports
    (q : Nat → Nat) (K a j : Nat) (ha : Admissible K q) (room : 3≤K)
    (abit : a<2) (jbit : j<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[15,8+9*a,7+9*j]) :
    wordPrefix q 3=[7,14+4*a,3+4*j+10*a] ∧
      carry q 1=0 ∧ carry q (K-1)=1 ∧
      carry q 2=1 ∧ carry q (K-2)=a ∧
      carry q 3=a ∧ carry q (K-3)=j := by
  have out0 : nextColumns q K 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have out1 : nextColumns q K 1=8+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=7+9*j :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := accepted61415InverseAt q K 0 15 0 0
    ha (by omega) zero rfl (by simpa using zero) out0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=7 at q0
  change carry q (K-1)=1 at far1
  change carry q 1=0 at low1
  obtain ⟨q1raw,far2raw,low2⟩ := accepted61415InverseAt q K 1 (8+9*a) 0 1
    ha (by omega) zero low1 far1 out1
    (by omega) (by omega) (by omega) (by decide)
  change q 1=10+(8+9*a)/2 at q1raw
  change carry q (K-2)=(8+9*a)%2 at far2raw
  have q1 : q 1=14+4*a := by
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> simpa using q1raw
  have far2 : carry q (K-2)=a := by
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> simpa using far2raw
  change carry q 2=1 at low2
  obtain ⟨q2raw,far3raw,low3⟩ := accepted61415InverseAt q K 2 (7+9*j) 1 a
    ha (by omega) zero low2 far2 out2
    (by omega) (by omega) (by omega) (by decide)
  change q 2=10*a+(7+9*j-1)/2 at q2raw
  change carry q (K-3)=(7+9*j-1)%2 at far3raw
  have q2 : q 2=3+4*j+10*a := by
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;>
      simpa [Nat.add_comm] using q2raw
  have far3 : carry q (K-3)=j := by
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> simpa using far3raw
  change carry q 3=a at low3
  have source : wordPrefix q 3=[7,14+4*a,3+4*j+10*a] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

/-- The accepted generic growing lower bound and nongrowing pair inversion
dispose of the new third3 case without a new scalar proof. -/
private theorem actual_seven_fourteen_three_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[7,14,3]) : False := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_three q R n d (by omega) mapR).trans head
  have dead : ∀ s,OverflowTail [14,3] s 16 1 1 → False := by
    intro s tail
    have lower := accepted61415SevenFourteenLower 3 s tail
    omega
  have zero := short_forward_nongrowing 7 [14,3]
    (by decide) (by decide) dead q R adR
    (by simpa using (show 3≤R by omega)) image
  have width : R=n := by simpa [nextWidth,zero] using next
  have out0 : nextColumns q R 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have out1 : nextColumns q R 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  obtain ⟨first,second,_low1,_far1,_low2,_far2⟩ :=
    accepted61415SevenFourteenPair q R adR (by omega) zero out0 out1
  exact actual_three_large_impossible (t-1) R r (by omega) (by omega) canR
    first (by change 13≤q 1; omega)


def FifteenEightSevenFamilyEarlierAt (t n a j : Nat) (d : Nat → Nat) : Prop :=
  a<2 ∧ j<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[15,8+9*a,7+9*j] ∧
  a=0 ∧ j=1 ∧ 7≤n ∧ 5≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[7,14,7] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=1 ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [15,8,16,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt (t-1) R r


/-- This entrance has third7+9*j, so the old third6+9*j family theorem
is deliberately not used. The existing7147 history is appended on SAME r. -/
theorem previous_fifteen_eight_seven_family
    (t n a j : Nat) (d : Nat → Nat) (abit : a<2) (jbit : j<2)
    (room : 5≤n) (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[15,8+9*a,7+9*j]) :
    FifteenEightSevenFamilyEarlierAt t n a j d := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have first : columnSum d n 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have zero := forward_head_gt_ten_nongrowing q R adR
    (by rw [mapR 0 (by omega),first] <;> decide)
  have width : R=n := by simpa [nextWidth,zero] using next
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨source,low1,far1,low2,far2raw,low3raw,far3raw⟩ :=
    nongrowing_fifteen_eight_seven_family_ports q R a j adR
      (by omega) abit jbit zero image
  have q0 : q 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=14+4*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have a0 : a=0 := by
    by_cases small : a=0
    · exact small
    · have a1 : a=1 := by omega
      have bad : wordPrefix q 2=[7,18] := by
        rw [prefix_two,q0,q1,a1]
      exact False.elim (BFifteenEightFamilyReturn.actual_seven_eighteen_impossible
        (t-1) R r (by omega) canR bad)
  have j1 : j=1 := by
    by_cases large : j=1
    · exact large
    · have j0 : j=0 := by omega
      have bad : wordPrefix q 3=[7,14,3] := by
        simpa only [a0,j0,Nat.mul_zero,Nat.add_zero] using source
      exact False.elim (actual_seven_fourteen_three_impossible
        (t-1) R r (by omega) canR bad)
  have refined : wordPrefix q 3=[7,14,7] := by
    simpa only [a0,j1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using source
  have far2 : carry q (R-2)=0 := far2raw.trans a0
  have low3 : carry q 3=0 := low3raw.trans a0
  have far3 : carry q (R-3)=1 := far3raw.trans j1
  have older := BFifteenEightFamilyReturn.previous_seven_fourteen_seven
    (t-1) R r (by omega) canR refined
  have roomR6 : 6≤R := older.2.2.1
  have roomR7 : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · have clash := far3
      rw [show R-3=3 by omega,low3] at clash
      omega
  have priorClock : 4≤t-1 := older.2.2.2.1
  obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
    accepted61415FourthPorts q R 0 adR (by omega) low3
  have reverse : SevenColumn.carry (q 3) c=1 := reverseRaw.trans far3
  have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
    have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
    rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
    simpa only [Nat.add_zero] using h
  have cut1 := accepted61415NextCut q R 0 0 1 zero low1 far1
  have cut2 := accepted61415NextCut q R 1 1 0 zero low2 far2
  have cut3 := accepted61415NextCut q R 2 0 1 zero low3 far3
  have cut4 := accepted61415NextCut q R 3 l c zero low4 far4
  have currentHead : wordPrefix (columnSum d n) 3=[15,8,16] := by
    simpa only [a0,j1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using head
  have second : columnSum d n 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) currentHead
  have third : columnSum d n 2=16 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) currentHead
  have head4 : wordPrefix (columnSum d n) 4=[15,8,16,columnSum d n 3] := by
    rw [prefix_four,first,second,third]
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  have trace := nongrowing_prefix q R 4 [15,8,16,columnSum d n 3]
    adR (by omega) zero image4
  exact ⟨abit,jbit,can,head,a0,j1,by omega,by omega,r,R,l,c,
    canR,adR,roomR7,priorClock,width,next,mapR,zero,refined,lbit,cbit,
    low1,far1,low2,far2,low3,far3,low4,far4,forward,reverse,emission,
    cut1,cut2,cut3,cut4,trace,older⟩


private theorem nongrowing_six_fourteen_fifteen_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[6,14,15]) :
    wordPrefix q 3=[3,7,7] ∧
      carry q 1=0 ∧ carry q (K-1)=0 ∧
      carry q 2=0 ∧ carry q (K-2)=0 ∧
      carry q 3=0 ∧ carry q (K-3)=1 := by
  have y0 : nextColumns q K 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=15 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := accepted61415InverseAt q K 0 6 0 0
    ha (by omega) zero rfl (by simpa using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=3 at q0
  change carry q (K-1)=0 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := accepted61415InverseAt q K 1 14 0 0
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=7 at q1
  change carry q (K-2)=0 at far2
  change carry q 2=0 at low2
  obtain ⟨q2,far3,low3⟩ := accepted61415InverseAt q K 2 15 0 0
    ha (by omega) zero low2 far2 y2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=7 at q2
  change carry q (K-3)=1 at far3
  change carry q 3=0 at low3
  have source : wordPrefix q 3=[3,7,7] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem growing_six_fourteen_fifteen_ports
    (q : Nat → Nat) (K Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[6,14,15,Y]) :
    ∃ a j f : Nat,a<2 ∧ j<2 ∧ f<2 ∧
      wordPrefix q 3=[15,8+9*a,7+9*j] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=j ∧
      carry q 3=j ∧ carry q (K-3)=f ∧
      SevenColumn.carry (7+9*j) f=j ∧
      OverflowTail [14,15,Y] (segment q 1 3) 15 1 1 := by
  have y1 : nextColumns q K 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 6 14 15 Y
    (by decide) (by decide) q K ha room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (K-1)
  let j := carry q (K-2)
  let f := carry q (K-3)
  have abit : a<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have jbit : j<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have fbit : f<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 6 8 1
    ha (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using y1)
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 8 7 a
    ha (by decide) (by omega) one (by decide) (by decide) abit
    (by simpa using q1) low2 upper2 (by simpa using y2)
  have back : SevenColumn.carry (7+9*j) f=j := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[15,8+9*a,7+9*j] := by rw [prefix_three,q0,q1,q2]
  exact ⟨a,j,f,abit,jbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,back,tail⟩


def SixFourteenFifteenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,14,15] ∧
  7≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 4≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧
      wordPrefix (columnSum r R) 3=[3,7,7] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=1 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [6,14,15,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
        BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt (t-1) R r) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      wordPrefix (columnSum r R) 3=[15,8,16] ∧ 5≤t-1 ∧
      ∃ f l c : Nat,f<2 ∧ l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
        carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry 16 f=1 ∧
        l=SevenColumn.carry (columnSum r R 3) 1 ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+1)%10+(16+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,0,5,true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,0,1,9,true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,1,f,Int.ofNat ((16+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [14,15,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
        FifteenEightSevenFamilyEarlierAt (t-1) R 0 1 r))


/-- Arbitrary-fourth61415. Exactly one current predecessor is selected.
The complete377 or new15816/7147 history is retained on that SAME row. -/
theorem previous_six_fourteen_fifteen
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,14,15]) :
    SixFourteenFifteenEarlierAt t n d := by
  have h0 : columnSum d n 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=15 :=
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
  have clock := actual_width_five_three t n d (by omega) can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR5 : 5≤R := by omega
  have head4 : wordPrefix (columnSum d n) 4=[6,14,15,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image := (image_three q R n d (by omega) mapR).trans head
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      nongrowing_six_fourteen_fifteen_ports q R adR (by omega) zero image
    have older := BSixFourteenFourteenReturn.previous_three_seven_seven
      (t-1) R r roomR5 canR source
    have roomR6 : 6≤R := older.2.2.1
    have roomR7 : 7≤R := by
      by_cases wide : 7≤R
      · exact wide
      · have clash := far3
        rw [show R-3=3 by omega,low3] at clash
        omega
    have priorClock : 4≤t-1 := older.2.2.2.1
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      accepted61415FourthPorts q R 0 adR (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=1 := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
      have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
      rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
      simpa only [Nat.add_zero] using h
    have cut1 := accepted61415NextCut q R 0 0 0 zero low1 far1
    have cut2 := accepted61415NextCut q R 1 0 0 zero low2 far2
    have cut3 := accepted61415NextCut q R 2 0 1 zero low3 far3
    have cut4 := accepted61415NextCut q R 3 l c zero low4 far4
    have trace := nongrowing_prefix q R 4 [6,14,15,columnSum d n 3]
      adR (by omega) zero image4
    refine ⟨can,head,by omega,by omega,r,R,canR,adR,roomR7,priorClock,
      next,mapR,Or.inl ?_⟩
    exact ⟨zero,width,source,l,c,lbit,cbit,low1,far1,low2,far2,low3,far3,
      low4,far4,forward,reverse,emission,cut1,cut2,cut3,cut4,trace,older⟩
  · have one : carry q R=1 := by
      have bound := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,j,f,abit,jbit,fbit,source,low1,far1raw,low2raw,far2raw,
      low3raw,far3,backRaw,tail⟩ :=
      growing_six_fourteen_fifteen_ports q R (columnSum d n 3)
        adR (by omega) one image4
    have older := previous_fifteen_eight_seven_family
      (t-1) R a j r abit jbit roomR5 canR source
    have details := older
    rcases details with ⟨_abit,_jbit,_can,_head,a0,j1,roomR7,priorClock,_history⟩
    have retained : FifteenEightSevenFamilyEarlierAt (t-1) R 0 1 r := by
      simpa only [a0,j1] using older
    have refined : wordPrefix q 3=[15,8,16] := by
      simpa only [a0,j1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using source
    have q0 : q 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) refined
    have q1 : q 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) refined
    have q2 : q 2=16 := congrArg (fun xs : List Nat => xs.getD 2 0) refined
    have far1 : carry q (R-1)=0 := far1raw.trans a0
    have low2 : carry q 2=0 := low2raw.trans a0
    have far2 : carry q (R-2)=1 := far2raw.trans j1
    have low3 : carry q 3=1 := low3raw.trans j1
    have back : SevenColumn.carry 16 f=1 := by
      simpa only [j1,Nat.mul_one] using backRaw
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      accepted61415FourthPorts q R 1 adR (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=f := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3+1)%10+(16+f)%10 := by
      have h := accepted61415GrowingEmission q R 3 adR (by omega) (by omega) one
      change nextColumns q R 3=(q 3+carry q 3)%10+
        (q 2+carry q (R-3))%10 at h
      rw [mapR 3 (by omega),low3,q2,far3] at h
      exact h
    have cut1 := accepted61415GrowingCut q R 0 1 0 5
      adR (by omega) one low1 far1 (by rw [q0])
    have cut2 := accepted61415GrowingCut q R 1 0 1 9
      adR (by omega) one low2 far2 (by rw [q1])
    have cut3 := accepted61415GrowingCut q R 2 1 f ((16+f)%10)
      adR (by omega) one low3 far3 (by rw [q2])
    have cut4 := accepted61415GrowingCut q R 3 l c ((q 3+c)%10)
      adR (by omega) one low4 far4 rfl
    refine ⟨can,head,by omega,by omega,r,R,canR,adR,roomR7,by omega,
      next,mapR,Or.inr ?_⟩
    exact ⟨one,width,refined,priorClock,f,l,c,fbit,lbit,cbit,
      low1,far1,low2,far2,low3,far3,low4,far4,back,forward,reverse,emission,
      cut1,cut2,cut3,cut4,tail,retained⟩


#print axioms Direct196Overflow.BSixFourteenFifteenReturn.previous_fifteen_eight_seven_family
#print axioms Direct196Overflow.BSixFourteenFifteenReturn.previous_six_fourteen_fifteen
#print axioms Direct196Overflow.BSixFourteenFifteenReturn.FifteenEightSevenFamilyEarlierAt
#print axioms Direct196Overflow.BSixFourteenFifteenReturn.SixFourteenFifteenEarlierAt

end Direct196Overflow.BSixFourteenFifteenReturn
