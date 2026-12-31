import Lean
import P196.Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible

/-! SOURCE_ONLY_UNCOMPILED. The complete residual100 incoming mode.
The nongrowing arm is excluded on the original actual predecessor.
The surviving growing source and all physical ports remain correlated:
[13,5,9,15,5+9*u], low1001u/far011uf. No full exclusion is claimed.
-/
namespace Direct196Overflow.BFourNineFifteenFiveElevenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (growing_prefix_frame growing_actual_interior_balance image_four
   actual_width_four_positive actual_width_five_three)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "reuse49151ReturnTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "reuse49151ReturnNine[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem final_eleven_cell
    (D u f : Nat) (bound : D≤18) (ubit : u<2) (fbit : f<2)
    (reverse : u=(D+f)/10)
    (emit : 11=(D+1)%10+(15+u)%10) :
    D=5+9*u ∧ (D+1)/10=u ∧ (5+9*u+f)/10=u := by
  have rem := Nat.mod_add_div (D+1) 10
  have mod := Nat.mod_lt (D+1) (by decide : 0<10)
  have source : D=5+9*u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
      rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;>
      simp only [Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one,
        Nat.reduceAdd] at emit reverse rem mod ⊢ <;> omega
  refine ⟨source,?_,?_⟩
  · rw [source]
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> decide
  · rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
      rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;> decide

private theorem four_nine_fifteen_five_eleven_growing_ports
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 5≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 5=[4,9,15,5,11]) :
    ∃ u f : Nat,u<2 ∧ f<2 ∧ wordPrefix q 5=[13,5,9,15,5+9*u] ∧
      carry q 1=1 ∧ carry q (K-1)=0 ∧
      carry q 2=0 ∧ carry q (K-2)=1 ∧
      carry q 3=0 ∧ carry q (K-3)=1 ∧
      carry q 4=1 ∧ carry q (K-4)=u ∧
      carry q 5=u ∧ carry q (K-5)=f ∧
      SevenColumn.carry (5+9*u) f=u := by
  have frame := growing_prefix_frame 4 [9,15,5,11] q K ad room one head
  have q0 : q 0=13 := by simpa only [SevenColumn.overflowFirst] using frame.1
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let a := carry q (K-1)
  let b := carry q (K-2)
  let c := carry q (K-3)
  let u := carry q (K-4)
  let f := carry q (K-5)
  have abit : a<2 := by
    have h:=carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le K 1); omega
  have bbit : b<2 := by
    have h:=carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le K 2); omega
  have cbit : c<2 := by
    have h:=carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le K 3); omega
  have ubit : u<2 := by
    have h:=carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le K 4); omega
  have fbit : f<2 := by
    have h:=carry_bounded q K ad.2.2.1 (K-5) (Nat.sub_le K 5); omega
  have y1 : nextColumns q K 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q K 3=5 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have y4 : nextColumns q K 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]; exact one
  obtain ⟨form1,low2a⟩ := growing_actual_interior_balance q K 1 4 5 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 y1
  change q 1=5+9*a at form1
  change carry q 2=a at low2a
  have reverse1 : SevenColumn.carry (5+9*a) b=a := by
    have h := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
    rw [show K-1-1=K-2 by omega,form1] at h
    exact h.symm
  have emit2 : 15=SevenColumn.lowDigit (q 2) a+
      SevenColumn.lowDigit (5+9*a) b := by
    have h:=reuse49151ReturnTen[growing_emission] q K 2 ad (by decide) (by omega) one
    rw [y2,low2a,form1] at h
    exact h
  obtain ⟨a0,b1,q2,low3scalar⟩ :=
    reuse49151ReturnNine[five_fifteen_source_boundary]
      a (q 2) b abit (by have h:=ad.2.2.1 2 (by omega); omega) bbit reverse1 emit2
  have q1 : q 1=5 := by simpa only [a0,Nat.mul_zero,Nat.add_zero] using form1
  have far1 : carry q (K-1)=0 := a0
  have far2 : carry q (K-2)=1 := b1
  have low2 : carry q 2=0 := low2a.trans a0
  have low3 : carry q 3=0 := by
    change SevenColumn.carry (q 2) (carry q 2)=0
    rw [low2a]
    exact low3scalar
  have reverse2 : b=(9+c)/10 := by
    have h:=(folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h
  have c1 : c=1 := by rw [b1] at reverse2; omega
  have far3 : carry q (K-3)=1 := c1
  have emit3 : 5=q 3%10 := by
    have h:=reuse49151ReturnTen[growing_emission] q K 3 ad (by decide) (by omega) one
    rw [y3,low3,q2,far3] at h
    exact h
  have reverse3 : 1=(q 3+u)/10 := by
    have h:=(folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
    rw [show K-1-3=K-4 by omega,far3] at h
    exact h
  have q3 : q 3=15 := by
    have bounded := ad.2.2.1 3 (by omega)
    have rem := Nat.mod_add_div (q 3) 10
    omega
  have low4 : carry q 4=1 := by
    change (q 3+carry q 3)/10=1
    rw [q3,low3]
  have emit4 : 11=(q 4+1)%10+(15+u)%10 := by
    have h:=reuse49151ReturnTen[growing_emission] q K 4 ad (by decide) (by omega) one
    rw [y4,low4,q3] at h
    exact h
  have reverse4 : u=(q 4+f)/10 := by
    have h:=(folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
    rw [show K-1-4=K-5 by omega] at h
    exact h
  obtain ⟨q4,low5scalar,back⟩ := final_eleven_cell
    (q 4) u f (ad.2.2.1 4 (by omega)) ubit fbit reverse4 emit4
  have low5 : carry q 5=u := by
    change (q 4+carry q 4)/10=u
    rw [low4]
    exact low5scalar
  have source5 : wordPrefix q 5=[13,5,9,15,5+9*u] := by
    change [q 0,q 1,q 2,q 3,q 4]=[13,5,9,15,5+9*u]
    rw [q0,q1,q2,q3,q4]
  exact ⟨u,f,ubit,fbit,source5,low1,far1,low2,far2,low3,far3,
    low4,rfl,low5,rfl,back⟩

private theorem source_width_corners
    (q : Nat → Nat) (R u f : Nat) (ad : Admissible R q)
    (room : 5≤R) (ubit : u<2)
    (head : wordPrefix q 5=[13,5,9,15,5+9*u])
    (low4 : carry q 4=1) (low5 : carry q 5=u)
    (far5 : carry q (R-5)=f) :
    9≤R ∧ (R=9 → u=1 ∧ f=1) ∧ (R=10 → f=u) := by
  have q2 : q 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have q3 : q 3=15 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have q4 : q 4=5+9*u := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have not5 : R≠5 := by
    intro equal
    subst R
    have center := ad.2.2.2.2 2 (by decide) (by decide)
    rw [q2] at center
    omega
  have not6 : R≠6 := by
    intro equal
    subst R
    have mirror := ad.2.2.2.1 2 (by decide)
    change q 2=q 3 at mirror
    rw [q2,q3] at mirror
    omega
  have not7 : R≠7 := by
    intro equal
    subst R
    have center := ad.2.2.2.2 3 (by decide) (by decide)
    rw [q3] at center
    omega
  have not8 : R≠8 := by
    intro equal
    subst R
    have mirror := ad.2.2.2.1 3 (by decide)
    change q 3=q 4 at mirror
    rw [q3,q4] at mirror
    omega
  refine ⟨by omega,?_,?_⟩
  · intro equal
    subst R
    have center := ad.2.2.2.2 4 (by decide) (by decide)
    rw [q4] at center
    have u1 : u=1 := by omega
    change carry q 4=f at far5
    exact ⟨u1,far5.symm.trans low4⟩
  · intro equal
    subst R
    change carry q 5=f at far5
    exact far5.symm.trans low5

def FourNineFifteenFiveElevenEarlierAt
    (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 5=[4,9,15,5,11] ∧
  10≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R u f : Nat),
    u<2 ∧ f<2 ∧
    Canonical (orbit 196 (t-1)) r R ∧
    Admissible R (columnSum r R) ∧
    9≤R ∧ R+1=n ∧ 3≤t-1 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    wordPrefix (columnSum r R) 5=[13,5,9,15,5+9*u] ∧
    SevenColumn.OverflowTail [9,15,5,11]
      (segment (columnSum r R) 1 4) 13 1 1 ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=u ∧
    carry (columnSum r R) 5=u ∧ carry (columnSum r R) (R-5)=f ∧
    SevenColumn.carry (5+9*u) f=u ∧
    actualState R (columnSum r R) 1=⟨1,1,0,3,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,0,1,6,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,0,1,0,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,1,u,Int.ofNat (5+u),true⟩ ∧
    actualState R (columnSum r R) 5=
      ⟨1,u,f,Int.ofNat ((5+9*u+f)%10),true⟩ ∧
    (R=9 → u=1 ∧ f=1) ∧ (R=10 → f=u) ∧
    columnSum d n 5=
      (columnSum r R 5+u)%10+(5+9*u+f)%10

theorem previous_four_nine_fifteen_five_eleven
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[4,9,15,5,11]) :
    FourNineFifteenFiveElevenEarlierAt t n d := by
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps⟩ :=
    ZeroGapASecondActual.previous_columns t n d positive can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have widthUpper : n≤R+1 := by
    rw [← next]
    unfold nextWidth
    split <;> omega
  have ownRoom : 5≤R := by omega
  have head4 : wordPrefix (columnSum d n) 4=[4,9,15,5] :=
    congrArg (List.take 4) head
  have fifth : columnSum d n 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have image4 : wordPrefix (nextColumns q R) 4=[4,9,15,5] :=
    (image_four q R n d (by omega) maps).trans head4
  have image5 : wordPrefix (nextColumns q R) 5=[4,9,15,5,11] := by
    change wordPrefix (nextColumns q R) 4 ++ [nextColumns q R 4]=[4,9,15,5,11]
    rw [image4,maps 4 (by omega),fifth]
  have one : carry q R=1 := by
    have bounded := carry_bounded q R ad.2.2.1 R (by omega)
    by_cases zero : carry q R=0
    · have width : R=n := by simpa [nextWidth,zero] using next
      exact False.elim
        (_root_.Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible.actual_nongrowing_to_four_nine_fifteen_five_eleven_impossible
          (t-1) R r (by omega) canR zero image5)
    · omega
  have width : R+1=n := by simpa [nextWidth,one] using next
  obtain ⟨u,f,ubit,fbit,source5,low1,far1,low2,far2,low3,far3,
    low4,far4,low5,far5,back⟩ :=
      four_nine_fifteen_five_eleven_growing_ports q R ad ownRoom one image5
  obtain ⟨ownNine,atNine,atTen⟩ :=
    source_width_corners q R u f ad ownRoom ubit source5 low4 low5 far5
  have clock := actual_width_five_three (t-1) R r (by omega) canR
  have q0 : q 0=13 := congrArg (fun xs : List Nat => xs.getD 0 0) source5
  have q1 : q 1=5 := congrArg (fun xs : List Nat => xs.getD 1 0) source5
  have q2 : q 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) source5
  have q3 : q 3=15 := congrArg (fun xs : List Nat => xs.getD 3 0) source5
  have q4 : q 4=5+9*u := congrArg (fun xs : List Nat => xs.getD 4 0) source5
  have cut1 := reuse49151ReturnTen[growing_next_cut] q R 0 1 0 3 ad
    (by omega) one low1 far1 (by rw [q0])
  have cut2 := reuse49151ReturnTen[growing_next_cut] q R 1 0 1 6 ad
    (by omega) one low2 far2 (by rw [q1])
  have cut3 := reuse49151ReturnTen[growing_next_cut] q R 2 0 1 0 ad
    (by omega) one low3 far3 (by rw [q2])
  have digit4 : (q 3+u)%10=5+u := by
    rw [q3]
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> decide
  have cut4 := reuse49151ReturnTen[growing_next_cut] q R 3 1 u (5+u) ad
    (by omega) one low4 far4 digit4
  have cut5 := reuse49151ReturnTen[growing_next_cut] q R 4 u f ((5+9*u+f)%10) ad
    (by omega) one low5 far5 (by rw [q4])
  have sixth : columnSum d n 5=(q 5+u)%10+(5+9*u+f)%10 := by
    have emission := reuse49151ReturnTen[growing_emission]
      q R 5 ad (by decide) (by omega) one
    rw [low5,q4,far5] at emission
    exact (maps 5 (by omega)).symm.trans emission
  have raw : SevenColumn.OverflowTail [9,15,5,11] (segment q 1 4) 13 1 1 := by
    have frame := growing_prefix_frame 4 [9,15,5,11] q R ad ownRoom one image5
    simpa only [SevenColumn.overflowFirst] using frame.2
  exact ⟨can,head,by omega,by omega,r,R,u,f,ubit,fbit,canR,ad,
    ownNine,width,clock,next,maps,one,source5,raw,low1,far1,low2,far2,
    low3,far3,low4,far4,low5,far5,back,cut1,cut2,cut3,cut4,cut5,
    atNine,atTen,sixth⟩

end Direct196Overflow.BFourNineFifteenFiveElevenReturn
#print axioms Direct196Overflow.BFourNineFifteenFiveElevenReturn.previous_four_nine_fifteen_five_eleven
#print axioms Direct196Overflow.BFourNineFifteenFiveElevenReturn.FourNineFifteenFiveElevenEarlierAt
