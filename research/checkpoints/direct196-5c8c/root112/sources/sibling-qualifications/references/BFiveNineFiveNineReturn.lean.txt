import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. Complete actual5959 incoming history.
The three nongrowing alternatives and all growing bits remain on one SAME
canonical predecessor. Coefficient-nine ambiguity is retained at both cells.
All generic utilities are direct accepted aliases or public theorem calls.
No transition query, native action, accepted-proof replay or restoration.
-/
namespace Direct196Overflow.BFiveNineFiveNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four growing_four_frame growing_actual_interior_balance
   actual_width_five_three nongrowing_prefix)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted5959Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted5959ThreeFourNine[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BThreeFourNineReturn
  let space := `Direct196Overflow.BThreeFourNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

-- Bridge the last cell into the already accepted complete579 source theorem.
-- This reuses its coefficient-nine classification rather than proving it again.
private theorem last_one_one_nine_from_accepted
    (x a b : Nat) (h : accepted5959Ten[NgCell] x 1 1 9 a b) :
    x=14 ∧ a=1 ∧ b=0 := by
  obtain ⟨hx,_ha,hb,low,high,balance⟩ := h
  have reverse : SevenColumn.carry x b=1 := high.symm
  have emission : 9=SevenColumn.lowDigit x 1+SevenColumn.lowDigit x b := by
    simp only [SevenColumn.lowDigit]
    omega
  have tail : NoOverflow [9] [x] 1 1 :=
    .cons (by omega) (by omega) reverse emission (.nil _ _)
  have raw : NoOverflow [5,7,9] [2,13,x] 0 0 := by
    refine NoOverflow.cons (z:=1) (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z:=1) (by decide) (by decide) (by decide) (by decide) tail
  have source := Actual196TwoFourteenOuterAncestry.five_seven_nine_nongrowing_source
    [2,13,x] raw
  have x14 : x=14 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have a1 : a=1 := by simpa only [x14,Nat.reduceAdd,Nat.reduceDiv] using low
  exact ⟨x14,a1,by omega⟩

private theorem nongrowing_five_nine_five_nine_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0) (head : wordPrefix (nextColumns q R) 4=[5,9,5,9]) :
    ∃ a b : Nat, a<2 ∧ b<2 ∧ b≤a ∧
      wordPrefix q 4=[2,9+5*a,12,14-10*a+5*b] ∧
      carry q 1=0 ∧ carry q (R-1)=1 ∧
      carry q 2=a ∧ carry q (R-2)=1 ∧
      carry q 3=1 ∧ carry q (R-3)=1-a ∧
      carry q 4=1-a+b ∧ carry q (R-4)=0 := by
  have y0 : nextColumns q R 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted5959Ten[ng_cell] q R 0 0 0 5 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,far1,low1⟩ := accepted5959Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := accepted5959Ten[ng_cell] q R 1 0 1 9 ad (by omega) zero low1 far1 y1
  obtain ⟨far2,branches⟩ := accepted5959Ten[ng_zero_one_nine] _ _ _ cell1
  rcases branches with ⟨q1,low2⟩ | ⟨q1,low2⟩
  · have cell2 := accepted5959Ten[ng_cell] q R 2 0 1 5 ad (by omega) zero low2 far2 y2
    obtain ⟨q2,far3,low3⟩ := accepted5959Ten[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
    have cell3 := accepted5959Ten[ng_cell] q R 3 1 1 9 ad (by omega) zero low3 far3 y3
    obtain ⟨q3,low4,far4⟩ := last_one_one_nine_from_accepted _ _ _ cell3
    exact ⟨0,0,by decide,by decide,by decide,
      by rw [prefix_four,q0,q1,q2,q3],low1,far1,low2,far2,low3,far3,low4,far4⟩
  · have cell2 := accepted5959Ten[ng_cell] q R 2 1 1 5 ad (by omega) zero low2 far2 y2
    obtain ⟨q2,far3,low3⟩ := accepted5959Ten[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
    have cell3 := accepted5959Ten[ng_cell] q R 3 1 0 9 ad (by omega) zero low3 far3 y3
    rcases accepted5959ThreeFourNine[ng_one_zero_nine] _ _ _ cell3 with
      ⟨q3,low4,far4⟩ | ⟨q3,low4,far4⟩
    · exact ⟨1,0,by decide,by decide,by decide,
        by rw [prefix_four,q0,q1,q2,q3],low1,far1,low2,far2,low3,far3,low4,far4⟩
    · exact ⟨1,1,by decide,by decide,by decide,
        by rw [prefix_four,q0,q1,q2,q3],low1,far1,low2,far2,low3,far3,low4,far4⟩

private theorem growing_five_nine_five_nine_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (one : carry q R=1) (head : wordPrefix (nextColumns q R) 4=[5,9,5,9]) :
    ∃ a b c f : Nat, a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧
      wordPrefix q 4=[14,4+9*a,1+9*b,8+9*c] ∧
      carry q 1=1 ∧ carry q (R-1)=a ∧
      carry q 2=a ∧ carry q (R-2)=b ∧
      carry q 3=b ∧ carry q (R-3)=c ∧
      carry q 4=c ∧ carry q (R-4)=f ∧
      SevenColumn.carry (8+9*c) f=c ∧
      OverflowTail [9,5,9] (segment q 1 3) 14 1 1 := by
  obtain ⟨q0,tail⟩ := growing_four_frame 5 9 5 9
    (by decide) (by decide) q R ad room one head
  change q 0=14 at q0
  have y1 : nextColumns q R 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let a := carry q (R-1)
  let b := carry q (R-2)
  let c := carry q (R-3)
  let f := carry q (R-4)
  have abit : a<2 := Nat.lt_succ_of_le (carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1))
  have bbit : b<2 := Nat.lt_succ_of_le (carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2))
  have cbit : c<2 := Nat.lt_succ_of_le (carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3))
  have fbit : f<2 := Nat.lt_succ_of_le (carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4))
  have upper1 : carry q (R-1+1)=1 := by rw [show R-1+1=R by omega]; exact one
  have upper2 : carry q (R-2+1)=a := by rw [show R-2+1=R-1 by omega]
  have upper3 : carry q (R-3+1)=b := by rw [show R-3+1=R-2 by omega]
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q R 1 5 4 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using q0) low1 upper1 y1
  change q 1=4+9*a at q1
  change carry q 2=a at low2
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q R 2 4 1 a ad
    (by decide) (by omega) one (by decide) (by decide) abit q1 low2 upper2 y2
  change q 2=1+9*b at q2
  change carry q 3=b at low3
  obtain ⟨q3,low4⟩ := growing_actual_interior_balance q R 3 1 8 b ad
    (by decide) (by omega) one (by decide) (by decide) bbit q2 low3 upper3 y3
  change q 3=8+9*c at q3
  change carry q 4=c at low4
  have back : SevenColumn.carry (8+9*c) f=c := by
    have h := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    rw [show R-1-3=R-4 by omega,q3] at h
    exact h.symm
  exact ⟨a,b,c,f,abit,bbit,cbit,fbit,by rw [prefix_four,q0,q1,q2,q3],
    low1,rfl,low2,rfl,low3,rfl,low4,rfl,back,tail⟩

private theorem room_five_nine_five_nine
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,9]) : 8≤n := by
  have room3 := accepted5959Ten[actual_width_at_least_three] t n d can
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d1 : columnSum d n 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  by_cases wide : 8≤n
  · exact wide
  · rcases (show n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega) with n3 | n4 | n5 | n6 | n7
    · have center := ad.2.2.2.2 1 (by omega) (by omega)
      rw [d1] at center
      omega
    · have mirror := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=2 by omega,d1,d2] at mirror
      omega
    · have center := ad.2.2.2.2 2 (by omega) (by omega)
      rw [d2] at center
      omega
    · have mirror := ad.2.2.2.1 2 (by omega)
      rw [show n-1-2=3 by omega,d2,d3] at mirror
      omega
    · have center := ad.2.2.2.2 3 (by omega) (by omega)
      rw [d3] at center
      omega

private theorem prior_clock_lift (t : Nat) (prior : 3≤t-1) : 4≤t := by omega

def FiveNineFiveNineIncomingAt (n R : Nat) (q : Nat → Nat) : Prop :=
  ((R=n ∧ carry q R=0 ∧ ∃ a b : Nat, a<2 ∧ b<2 ∧ b≤a ∧
    wordPrefix q 4=[2,9+5*a,12,14-10*a+5*b] ∧
    carry q 1=0 ∧ carry q (R-1)=1 ∧
    carry q 2=a ∧ carry q (R-2)=1 ∧
    carry q 3=1 ∧ carry q (R-3)=1-a ∧
    carry q 4=1-a+b ∧ carry q (R-4)=0 ∧
    actualState R q 1=⟨0,0,1,-1,true⟩ ∧
    actualState R q 2=⟨0,a,1,-1,true⟩ ∧
    actualState R q 3=⟨0,1,1-a,-1,true⟩ ∧
    actualState R q 4=⟨0,1-a+b,0,-1,true⟩ ∧
    (R=8 → a=1 ∧ b=0) ∧
    NoOverflow [5,9,5,9] (wordPrefix q 4) 0 0) ∨
   (R+1=n ∧ carry q R=1 ∧ ∃ a b c f : Nat, a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧
    wordPrefix q 4=[14,4+9*a,1+9*b,8+9*c] ∧
    carry q 1=1 ∧ carry q (R-1)=a ∧
    carry q 2=a ∧ carry q (R-2)=b ∧
    carry q 3=b ∧ carry q (R-3)=c ∧
    carry q 4=c ∧ carry q (R-4)=f ∧
    SevenColumn.carry (8+9*c) f=c ∧
    actualState R q 1=⟨1,1,a,Int.ofNat (4+a),true⟩ ∧
    actualState R q 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩ ∧
    actualState R q 3=⟨1,b,c,Int.ofNat ((1+9*b+c)%10),true⟩ ∧
    actualState R q 4=⟨1,c,f,Int.ofNat ((8+9*c+f)%10),true⟩ ∧
    (R=7 → c=0 ∧ f=b) ∧ (R=8 → f=c) ∧
    OverflowTail [9,5,9] (segment q 1 3) 14 1 1))

def FiveNineFiveNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    FiveNineFiveNineIncomingAt n R (columnSum r R)

theorem previous_five_nine_five_nine
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,9]) :
    FiveNineFiveNineEarlierAt t n d := by
  have room := room_five_nine_five_nine t n d can head
  have clock := actual_width_five_three t n d (by omega) can
  obtain ⟨r,R,canR,next,maps⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR : 7≤R := by omega
  have prior := actual_width_five_three (t-1) R r (by omega) canR
  have image := (image_four q R n d (by omega) maps).trans head
  have modes : carry q R=0 ∨ carry q R=1 := by
    have bit := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
    omega
  refine ⟨can,head,room,prior_clock_lift t prior,r,R,canR,ad,roomR,prior,next,maps,?_⟩
  rcases modes with zero | one
  · have width : R=n := by simpa [nextWidth,zero] using next
    obtain ⟨a,b,abit,bbit,ba,source,low1,far1,low2,far2,low3,far3,low4,far4⟩ :=
      nongrowing_five_nine_five_nine_ports q R ad (by omega) zero image
    have cut1 := accepted5959Ten[nongrowing_next_cut] q R 0 0 1 zero low1 far1
    have cut2 := accepted5959Ten[nongrowing_next_cut] q R 1 a 1 zero low2 far2
    have cut3 := accepted5959Ten[nongrowing_next_cut] q R 2 1 (1-a) zero low3 far3
    have cut4 := accepted5959Ten[nongrowing_next_cut] q R 3 (1-a+b) 0 zero low4 far4
    have eight : R=8 → a=1 ∧ b=0 := by
      intro R8
      have meet : 1-a+b=0 := by
        rw [show R-4=4 by omega,low4] at far4
        exact far4
      omega
    have raw := nongrowing_prefix q R 4 [5,9,5,9] ad (by omega) zero image
    exact Or.inl ⟨width,zero,a,b,abit,bbit,ba,source,low1,far1,low2,far2,
      low3,far3,low4,far4,cut1,cut2,cut3,cut4,eight,raw⟩
  · have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,b,c,f,abit,bbit,cbit,fbit,source,low1,far1,low2,far2,low3,far3,low4,far4,back,tail⟩ :=
      growing_five_nine_five_nine_ports q R ad (by omega) one image
    have q0 : q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=1+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have q3 : q 3=8+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) source
    have cut1 := accepted5959Ten[growing_next_cut] q R 0 1 a (4+a) ad (by omega)
      one low1 far1 (by rw [q0]; omega)
    have cut2 := accepted5959Ten[growing_next_cut] q R 1 a b ((4+9*a+b)%10) ad (by omega)
      one low2 far2 (by rw [q1])
    have cut3 := accepted5959Ten[growing_next_cut] q R 2 b c ((1+9*b+c)%10) ad (by omega)
      one low3 far3 (by rw [q2])
    have cut4 := accepted5959Ten[growing_next_cut] q R 3 c f ((8+9*c+f)%10) ad (by omega)
      one low4 far4 (by rw [q3])
    have seven : R=7 → c=0 ∧ f=b := by
      intro R7
      have center := ad.2.2.2.2 3 (by omega) (by omega)
      rw [q3] at center
      have c0 : c=0 := by omega
      have fb : f=b := by
        rw [show R-4=3 by omega,low3] at far4
        exact far4.symm
      exact ⟨c0,fb⟩
    have eight : R=8 → f=c := by
      intro R8
      rw [show R-4=4 by omega,low4] at far4
      exact far4.symm
    exact Or.inr ⟨width,one,a,b,c,f,abit,bbit,cbit,fbit,source,
      low1,far1,low2,far2,low3,far3,low4,far4,back,cut1,cut2,cut3,cut4,seven,eight,tail⟩

#print axioms Direct196Overflow.BFiveNineFiveNineReturn.previous_five_nine_five_nine
#print axioms Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineIncomingAt
#print axioms Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineEarlierAt
end Direct196Overflow.BFiveNineFiveNineReturn
