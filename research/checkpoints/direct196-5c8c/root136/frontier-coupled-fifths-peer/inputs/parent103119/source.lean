import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BandP1EscapeRestriction

/-! SOURCE_ONLY_UNCOMPILED.
Complementary actual [10,3,11,9] incoming history. The nongrowing source
[5,1,15,14] and every growing [9,13,7+9*a,2+9*b] profile are retained.
The growing low first carry is zero. All widths and clocks are derived
from the supplied actual row; no occurrence is inferred from local profiles.
Accepted helpers are referenced directly, without copied proof bodies.
-/
namespace Direct196Overflow.BTenThreeElevenNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four actual_width_five_three)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (nongrowing_prefix)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted103119Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted103119Escape[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let space := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem ng_one_one_nine (x a b : Nat)
    (cell : accepted103119Ten[NgCell] x 1 1 9 a b) :
    x=14 ∧ a=1 ∧ b=0 := by
  rcases cell with ⟨bound,abit,bbit,forward,reverse,emission⟩
  have a1 : a=1 := by omega
  constructor
  · omega
  constructor <;> omega

private theorem nongrowing_ten_three_eleven_nine_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[10,3,11,9]) :
    wordPrefix q 4=[5,1,15,14] ∧
      carry q 1=0 ∧ carry q (R-1)=0 ∧
      carry q 2=0 ∧ carry q (R-2)=1 ∧
      carry q 3=1 ∧ carry q (R-3)=1 ∧
      carry q 4=1 ∧ carry q (R-4)=0 := by
  have y0 : nextColumns q R 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=11 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted103119Ten[ng_cell] q R 0 0 0 10 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted103119Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=5 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have cell1 := accepted103119Ten[ng_cell] q R 1 0 0 3 ad (by omega) zero low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted103119Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=1 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=1 at far2
  have cell2 := accepted103119Ten[ng_cell] q R 2 0 1 11 ad (by omega) zero low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted103119Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=15 at source2
  change carry q 3=1 at low3
  change carry q (R-3)=1 at far3
  have cell3 := accepted103119Ten[ng_cell] q R 3 1 1 9 ad (by omega) zero low3 far3 y3
  obtain ⟨source3,low4,far4⟩ := ng_one_one_nine _ _ _ cell3
  change carry q 4=1 at low4
  change carry q (R-4)=0 at far4
  exact ⟨by rw [prefix_four,source0,source1,source2,source3],
    low1,far1,low2,far2,low3,far3,low4,far4⟩

private theorem growing_ten_three_eleven_nine_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (one : carry q R=1)
    (head : wordPrefix (nextColumns q R) 4=[10,3,11,9]) :
    OverflowTail [3,11,9] (segment q 1 3) 9 0 1 ∧
    ∃ a b f : Nat, a<2 ∧ b<2 ∧ f<2 ∧
      wordPrefix q 4=[9,13,7+9*a,2+9*b] ∧
      carry q 1=0 ∧ carry q (R-1)=1 ∧
      carry q 2=1 ∧ carry q (R-2)=a ∧
      carry q 3=a ∧ carry q (R-3)=b ∧
      carry q 4=b ∧ carry q (R-4)=f ∧
      SevenColumn.carry (2+9*b) f=b := by
  obtain ⟨source0,tail⟩ :=
    accepted103119Escape[ten_head_growing_four_frame]
      3 11 9 q R ad room one head
  have y1 : nextColumns q R 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=11 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have low1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [source0]
  have reverse0 := (folded_carry_transition q R 0 (by omega) ad.2.2.2.1).2
  have back0 : 1=(9+carry q (R-1))/10 := by
    simpa only [Nat.sub_zero,source0,one] using reverse0
  have bit0 := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
  have far1 : carry q (R-1)=1 := by omega
  let a := carry q (R-2)
  let b := carry q (R-3)
  let f := carry q (R-4)
  have abit : a<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2)
    omega
  have bbit : b<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
    omega
  have fbit : f<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
    omega
  have emission1 := accepted103119Ten[growing_emission]
    q R 1 ad (by decide) (by omega) one
  rw [y1,low1,show 1-1=0 by decide,source0,far1] at emission1
  have residue1 : 3=q 1%10 := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using emission1
  have reverse1 : 1=(q 1+a)/10 := by
    have h := (folded_carry_transition q R 1 (by omega) ad.2.2.2.1).2
    rw [far1,show R-1-1=R-2 by omega] at h
    exact h
  have source1 : q 1=13 := by
    have bound := ad.2.2.1 1 (by omega)
    have division := Nat.mod_add_div (q 1) 10
    have choices : q 1=3 ∨ q 1=13 := by omega
    rcases choices with small | large
    · rw [small] at reverse1
      omega
    · exact large
  have low2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [source1,low1]
  have emission2 := accepted103119Ten[growing_emission]
    q R 2 ad (by decide) (by omega) one
  rw [y2,low2,source1] at emission2
  change 4+7=lowDigit (q 2) 1+lowDigit (4+9*1) a at emission2
  have reverse2 : SevenColumn.carry (q 2) b=a := by
    have h := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
    rw [show R-1-2=R-3 by omega] at h
    exact h.symm
  have previous2 : SevenColumn.carry (4+9*1) a=1 := by
    change (4+9*1+a)/10=1
    omega
  obtain ⟨source2,carry2⟩ := growing_source_balance 4 7 1 (q 2) a b
    (by decide) (by decide) (by decide)
    (by have h := ad.2.2.1 2 (by omega); omega) abit bbit
    previous2 emission2 reverse2
  have low3 : carry q 3=a := by
    change (q 2+carry q 2)/10=a
    rw [low2]
    exact carry2
  have emission3 := accepted103119Ten[growing_emission]
    q R 3 ad (by decide) (by omega) one
  rw [y3,low3,source2] at emission3
  change 7+2=lowDigit (q 3) a+lowDigit (7+9*a) b at emission3
  have reverse3 : SevenColumn.carry (q 3) f=b := by
    have h := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    rw [show R-1-3=R-4 by omega] at h
    exact h.symm
  have previous3 : SevenColumn.carry (7+9*a) b=a := by
    simpa only [source2] using reverse2
  obtain ⟨source3,carry3⟩ := growing_source_balance 7 2 a (q 3) b f
    (by decide) (by decide) abit
    (by have h := ad.2.2.1 3 (by omega); omega) bbit fbit
    previous3 emission3 reverse3
  have low4 : carry q 4=b := by
    change (q 3+carry q 3)/10=b
    rw [low3]
    exact carry3
  have back : SevenColumn.carry (2+9*b) f=b := by
    simpa only [source3] using reverse3
  exact ⟨tail,a,b,f,abit,bbit,fbit,
    by rw [prefix_four,source0,source1,source2,source3],
    low1,far1,low2,rfl,low3,rfl,low4,rfl,back⟩

def TenThreeElevenNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[10,3,11,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R=n ∧ 9≤R ∧ carry (columnSum r R) R=0 ∧
      NoOverflow [10,3,11,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
      wordPrefix (columnSum r R) 4=[5,1,15,14] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1 ∧
      carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,1,-1,true⟩ ∧
      actualState R (columnSum r R) 4=⟨0,1,0,-1,true⟩) ∨
     (R+1=n ∧ carry (columnSum r R) R=1 ∧
      OverflowTail [3,11,9] (segment (columnSum r R) 1 3) 9 0 1 ∧
      ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧
      wordPrefix (columnSum r R) 4=[9,13,7+9*a,2+9*b] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=a ∧
      carry (columnSum r R) 3=a ∧ carry (columnSum r R) (R-3)=b ∧
      carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=f ∧
      SevenColumn.carry (2+9*b) f=b ∧
      actualState R (columnSum r R) 1=⟨1,0,1,0,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,a,Int.ofNat ((13+a)%10),true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,a,b,Int.ofNat ((7+9*a+b)%10),true⟩ ∧
      actualState R (columnSum r R) 4=⟨1,b,f,Int.ofNat ((2+9*b+f)%10),true⟩ ∧
      (R=7 → b=0 ∧ f=a) ∧ (R=8 → f=b)))

theorem previous_ten_three_eleven_nine
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,3,11,9]) :
    TenThreeElevenNineEarlierAt t n d := by
  have head3 := first_three_of_four (columnSum d n) 10 3 11 9 head
  have room5 := accepted103119Ten[actual_room_five_of_three]
    t n 10 3 11 d can head3 (by decide) (by decide)
  have currentAd : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have current2 : columnSum d n 2=11 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have five : n=5 := by omega
      have center := currentAd.2.2.2.2 2 (by omega) (by omega)
      rw [current2] at center
      omega
  have clock := actual_width_five_three t n d room5 can
  obtain ⟨r,R,canR,next,maps⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR5 : 5≤R := by omega
  have priorClock := actual_width_five_three (t-1) R r roomR5 canR
  have image := (image_four q R n d (by omega) maps).trans head
  have modes : carry q R=0 ∨ carry q R=1 := by
    have bit := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
    omega
  rcases modes with zero | one
  · have width : R=n := by simpa only [nextWidth,zero,if_pos rfl] using next
    obtain ⟨source,low1,far1,low2,far2,low3,far3,low4,far4⟩ :=
      nongrowing_ten_three_eleven_nine_ports q R ad (by omega) zero image
    have source2 : q 2=15 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) source
    have source3 : q 3=14 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) source
    have roomR9 : 9≤R := by
      by_cases wide : 9≤R
      · exact wide
      · have corners : R=6 ∨ R=7 ∨ R=8 := by omega
        rcases corners with six | seven | eight
        · have reflected := ad.2.2.2.1 2 (by omega)
          rw [show R-1-2=3 by omega,source2,source3] at reflected
          omega
        · rw [show R-4=3 by omega,low3] at far4
          omega
        · rw [show R-4=4 by omega,low4] at far4
          omega
    have no := nongrowing_prefix q R 4 [10,3,11,9] ad (by omega) zero image
    have cut1 := accepted103119Ten[nongrowing_next_cut] q R 0 0 0 zero low1 far1
    have cut2 := accepted103119Ten[nongrowing_next_cut] q R 1 0 1 zero low2 far2
    have cut3 := accepted103119Ten[nongrowing_next_cut] q R 2 1 1 zero low3 far3
    have cut4 := accepted103119Ten[nongrowing_next_cut] q R 3 1 0 zero low4 far4
    exact ⟨can,head,by omega,by omega,r,R,canR,ad,by omega,priorClock,next,maps,
      Or.inl ⟨width,roomR9,zero,no,source,
        low1,far1,low2,far2,low3,far3,low4,far4,cut1,cut2,cut3,cut4⟩⟩
  · have width : R+1=n := by
      simpa only [nextWidth,one,if_neg (by decide : (1:Nat)≠0)] using next
    obtain ⟨tail,a,b,f,abit,bbit,fbit,source,
      low1,far1,low2,far2,low3,far3,low4,far4,back⟩ :=
      growing_ten_three_eleven_nine_ports q R ad (by omega) one image
    have source0 : q 0=9 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) source
    have source1 : q 1=13 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) source
    have source2 : q 2=7+9*a :=
      congrArg (fun xs : List Nat => xs.getD 2 0) source
    have source3 : q 3=2+9*b :=
      congrArg (fun xs : List Nat => xs.getD 3 0) source
    have roomR7 : 7≤R := by
      by_cases wide : 7≤R
      · exact wide
      · have corners : R=5 ∨ R=6 := by omega
        rcases corners with five | six
        · have reflected := ad.2.2.2.1 1 (by omega)
          rw [show R-1-1=3 by omega,source1,source3] at reflected
          omega
        · have reflected := ad.2.2.2.1 2 (by omega)
          rw [show R-1-2=3 by omega,source2,source3] at reflected
          omega
    have cut1 := accepted103119Ten[growing_next_cut] q R 0 0 1 0 ad (by omega)
      one low1 far1 (by rw [source0])
    have cut2 := accepted103119Ten[growing_next_cut] q R 1 1 a ((13+a)%10)
      ad (by omega) one low2 far2 (by rw [source1])
    have cut3 := accepted103119Ten[growing_next_cut] q R 2 a b ((7+9*a+b)%10)
      ad (by omega) one low3 far3 (by rw [source2])
    have cut4 := accepted103119Ten[growing_next_cut] q R 3 b f ((2+9*b+f)%10)
      ad (by omega) one low4 far4 (by rw [source3])
    have widthSeven : R=7 → b=0 ∧ f=a := by
      intro seven
      have center := ad.2.2.2.2 3 (by omega) (by omega)
      rw [source3] at center
      have b0 : b=0 := by omega
      have equal : R-4=3 := by omega
      rw [equal,low3] at far4
      exact ⟨b0,far4.symm⟩
    have widthEight : R=8 → f=b := by
      intro eight
      rw [show R-4=4 by omega,low4] at far4
      exact far4.symm
    exact ⟨can,head,by omega,by omega,r,R,canR,ad,roomR7,priorClock,next,maps,
      Or.inr ⟨width,one,tail,a,b,f,abit,bbit,fbit,source,
        low1,far1,low2,far2,low3,far3,low4,far4,back,
        cut1,cut2,cut3,cut4,widthSeven,widthEight⟩⟩

end Direct196Overflow.BTenThreeElevenNineReturn
#print axioms Direct196Overflow.BTenThreeElevenNineReturn.previous_ten_three_eleven_nine
#print axioms Direct196Overflow.BTenThreeElevenNineReturn.TenThreeElevenNineEarlierAt
