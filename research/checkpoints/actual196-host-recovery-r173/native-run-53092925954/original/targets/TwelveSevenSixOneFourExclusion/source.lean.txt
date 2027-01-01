import Lean.PrivateName
import P196.Actual196TwoFourteenPZeroAZeroGrowing
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness
import P196.Actual196FourteenSourceNineReturnSlice03
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED.
The actual [12,7,6,1,4] corner follows the original CP152 two-step witnesses.
Only their fifth columns are attached here. The emitted-nine fourth retains its
physical low/high ports. The final ordinary A8/B6 balance contradicts fifth4.
No inverse/forward evaluator, accepted-provider replay or native action is used.
-/
namespace P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "twelveOneCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let declaration := `Direct196Overflow.BTenEighteenZeroNineReturn ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "twelveOneGap[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let declaration := `Direct196Overflow.ZeroGapASecondActual ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem first_known_word :
    NoOverflow [12,7,6,1,4] [6,3,13,0,2] 0 0 := by
  refine NoOverflow.cons (a:=6) (z:=0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (a:=3) (z:=1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (a:=13) (z:=0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (a:=0) (z:=0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (a:=2) (z:=0)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem first_source_five
    (s : List Nat) (h : NoOverflow [12,7,6,1,4] s 0 0) :
    s=[6,3,13,0,2] := by
  exact Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique
    [12,7,6,1,4] s [6,3,13,0,2] 0 0
    (by
      intro v member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) h first_known_word

private theorem middle_source_five
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 5≤K)
    (mode : DecimalDigits.carry q K=0)
    (source : wordPrefix q 3=[3,1,16])
    (image : wordPrefix (nextColumns q K) 5=[6,3,13,0,2]) :
    wordPrefix q 5=[3,1,16,9,10] := by
  have q0 : q 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=1 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=16 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have low2 : DecimalDigits.carry q 2=0 := by
    change (q 1+(q 0+0)/10)/10=0
    rw [q0,q1] <;> decide
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+DecimalDigits.carry q 2)/10=1
    rw [q2,low2] <;> decide
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  have far3Bound := DecimalDigits.carry_bounded q K ad.2.2.1
    (K-1-2) (by omega)
  have high2 : DecimalDigits.carry q (K-2)=1 := by
    rw [q2] at reverse2
    omega
  have y2 : nextColumns q K 2=13 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell2 := twelveOneCell[ng_cell] q K 2 0 1 13 ad
    (by omega) mode low2 high2 y2
  obtain ⟨_source2,high3,_next3⟩ :=
    twelveOneCell[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change DecimalDigits.carry q (K-3)=1 at high3
  have y3 : nextColumns q K 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell3 := twelveOneCell[ng_cell] q K 3 1 1 0 ad
    (by omega) mode low3 high3 y3
  obtain ⟨q3,low4,high4⟩ := twelveOneCell[ng_one_one_zero] _ _ _ cell3
  change q 3=9 at q3
  change DecimalDigits.carry q 4=1 at low4
  change DecimalDigits.carry q (K-4)=1 at high4
  have y4 : nextColumns q K 4=2 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have cell4 := twelveOneCell[ng_cell] q K 4 1 1 2 ad
    (by omega) mode low4 high4 y4
  obtain ⟨q4,_far5,_low5⟩ :=
    twelveOneCell[ng_old_inverse] _ _ _ _ _ _ cell4
      (by decide) (by decide) (by decide) (by decide)
  change q 4=10 at q4
  change [q 0,q 1,q 2,q 3,q 4]=[3,1,16,9,10]
  rw [q0,q1,q2,q3,q4]

private theorem earlier_source_five
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 5≤K)
    (mode : DecimalDigits.carry q K=0)
    (source : wordPrefix q 3=[1,10,17])
    (image : wordPrefix (nextColumns q K) 5=[3,1,16,9,10]) :
    wordPrefix q 5=[1,10,17,14,4] := by
  have q0 : q 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=17 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have low2 : DecimalDigits.carry q 2=1 := by
    change (q 1+(q 0+0)/10)/10=1
    rw [q0,q1] <;> decide
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+DecimalDigits.carry q 2)/10=1
    rw [q2,low2] <;> decide
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  have far3Bound := DecimalDigits.carry_bounded q K ad.2.2.1
    (K-1-2) (by omega)
  rw [show K-1-2=K-3 by omega] at reverse2 far3Bound
  have high2 : DecimalDigits.carry q (K-2)=1 := by
    rw [q2] at reverse2
    omega
  have y2 : nextColumns q K 2=16 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell2 := twelveOneCell[ng_cell] q K 2 1 1 16 ad
    (by omega) mode low2 high2 y2
  obtain ⟨_source2,high3,_next3⟩ :=
    twelveOneCell[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change DecimalDigits.carry q (K-3)=1 at high3
  have y3 : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell3 := twelveOneCell[ng_cell] q K 3 1 1 9 ad
    (by omega) mode low3 high3 y3
  have chosen : q 3=14 ∧ DecimalDigits.carry q 4=1 ∧
      DecimalDigits.carry q (K-4)=0 := by
    obtain ⟨_bound,_nextBound,_farBound,_low,_reverse,_emission⟩ := cell3
    omega
  obtain ⟨q3,low4,high4⟩ := chosen
  have y4 : nextColumns q K 4=10 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have cell4 := twelveOneCell[ng_cell] q K 4 1 0 10 ad
    (by omega) mode low4 high4 y4
  obtain ⟨q4,_far5,_low5⟩ :=
    twelveOneCell[ng_old_inverse] _ _ _ _ _ _ cell4
      (by decide) (by decide) (by decide) (by decide)
  change q 4=4 at q4
  change [q 0,q 1,q 2,q 3,q 4]=[1,10,17,14,4]
  rw [q0,q1,q2,q3,q4]

private theorem actual_one_ten_seventeen_fourteen_four_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,10,17,14,4]) : False := by
  have word4 := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[1,10,17,14] at word4
  obtain ⟨e,K,ce,sameWidth,_sourceRoom,_width,columns,mode,a,_w,ha,_zeroLe,source,_tail⟩ :=
    Actual196TwoFourteenPZeroAZeroGrowing.actual_one_ten_high_growing_previous
      t W 0 14 d (by omega) (by decide) can word4
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ ce
  have sourceRoom : 5≤K := by omega
  have image : wordPrefix (nextColumns q K) 5=[1,10,17,14,4] :=
    (twelveOneGap[prefix_congr] (nextColumns q K) (columnSum d W)
      W 5 (by omega) columns).trans word
  have q0 : q 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=8+9*a := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have low3 : DecimalDigits.carry q 3=a := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10=a
    rw [q0,q1,q2]
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> decide
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  have far3Bound := DecimalDigits.carry_bounded q K ad.2.2.1
    (K-1-2) (by omega)
  have high2 : DecimalDigits.carry q (K-2)=a := by
    rw [q2] at reverse2
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega
  have highFor3 : DecimalDigits.carry q (K-3+1)=a := by
    have index : K-3+1=K-2 := by omega
    rw [index]
    exact high2
  have y3 : nextColumns q K 3=14 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  obtain ⟨q3,low4⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
      q K 3 8 6 a ad (by decide) (by omega) mode
      (by decide) (by decide) ha q2 low3 highFor3 y3
  let b := DecimalDigits.carry q (K-3)
  let c := DecimalDigits.carry q (K-4)
  change q 3=6+9*b at q3
  change DecimalDigits.carry q 4=b at low4
  have hb : b<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
    change b≤1 at bound
    omega
  have hc : c<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
    change c≤1 at bound
    omega
  have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  have index : K-1-3=K-4 := by omega
  rw [index,q3] at reverse3
  have previous : SevenColumn.carry (6+9*b) c=b := by
    exact reverse3.symm
  have y4 : nextColumns q K 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have emission := twelveOneCell[growing_emission] q K 4 ad
    (by decide) (by omega) mode
  rw [y4,low4,q3] at emission
  change 4=SevenColumn.lowDigit (q 4) b+SevenColumn.lowDigit (6+9*b) c at emission
  have bound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      6 b 4 (q 4) c hb hc previous emission
  omega

theorem actual_twelve_seven_six_one_four_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[12,7,6,1,4]) : False := by
  have room6 : 6≤W := by
    apply Nat.le_of_not_lt
    intro small
    have ad := canonical_admissible _ _ _ can
    have first : columnSum d W 0=12 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have fifth : columnSum d W 4=4 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) word
    have mirror := ad.2.2.2.1 0 (by omega)
    have index : W-1-0=4 := by omega
    rw [index,first,fifth] at mirror
    omega
  have word4 := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[12,7,6,1] at word4
  obtain ⟨e,K,ce,kw,_widthE,columnsE,modeE,_oldRawE⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t W 12 7 6 1 d room can word4
      (by
        intro q J ad _room image
        have head : nextColumns q J 0=12 :=
          congrArg (fun xs : List Nat => xs.getD 0 0) image
        exact Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
          q J ad (by omega))
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ ce
  have imageE : wordPrefix (nextColumns q K) 5=[12,7,6,1,4] :=
    (twelveOneGap[prefix_congr] (nextColumns q K) (columnSum d W)
      W 5 (by omega) columnsE).trans word
  have rawE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 5 [12,7,6,1,4] adE (by omega) modeE imageE
  have sourceE := first_source_five (wordPrefix q 5) rawE
  have sourceE4 := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[6,3,13,0] at sourceE4
  have two :=
    Actual196TwoFourteenPZeroAZero.actual_six_three_high_two_predecessors
      (t-1) K 1 0 0 e (by omega) (by decide) (by decide) ce sourceE4
  obtain ⟨f,J,_w,g,H,_v,stepF,stepG⟩ := two
  obtain ⟨cf,jk,_widthF,columnsF,modeF,_currentF,sourceF4,_rawF⟩ := stepF
  obtain ⟨cg,hj,_widthG,columnsG,modeG,_currentG,sourceG4,_rawG⟩ := stepG
  let r := columnSum f J
  have adF : Admissible J r := canonical_admissible _ _ _ cf
  have imageF : wordPrefix (nextColumns r J) 5=[6,3,13,0,2] :=
    (twelveOneGap[prefix_congr] (nextColumns r J) (columnSum e K)
      K 5 (by omega) columnsF).trans sourceE
  have sourceF3 := congrArg (fun xs : List Nat => xs.take 3) sourceF4
  change wordPrefix r 3=[3,1,16] at sourceF3
  have sourceF := middle_source_five r J adF (by omega) modeF sourceF3 imageF
  let s := columnSum g H
  have adG : Admissible H s := canonical_admissible _ _ _ cg
  have imageG : wordPrefix (nextColumns s H) 5=[3,1,16,9,10] :=
    (twelveOneGap[prefix_congr] (nextColumns s H) (columnSum f J)
      J 5 (by omega) columnsG).trans sourceF
  have sourceG3 := congrArg (fun xs : List Nat => xs.take 3) sourceG4
  change wordPrefix s 3=[1,10,17] at sourceG3
  have sourceG := earlier_source_five s H adG (by omega) modeG sourceG3 imageG
  exact actual_one_ten_seventeen_fourteen_four_impossible
    (((t-1)-1)-1) H g (by omega) cg sourceG

#print axioms actual_twelve_seven_six_one_four_impossible
end P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion
