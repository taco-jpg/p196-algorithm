import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyHighFirstRestriction
import P196.Actual196FourteenSourceEighteenModes

/-! SOURCE_ONLY_UNCOMPILED.
Necessary sixth-column bound for the fourth-three continuation.
Both incoming modes of the intermediate [5,6,6,4,11] row are retained
until their separate bounds are proved. No occurrence or P196 resolution
is asserted. Previously verified suppliers are used by their exact contracts. -/
namespace P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "threeBoundPrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem grow_six_second
    (x a b : Nat) (_hx : x≤18) (_ha : a≤1) (_hb : b≤1)
    (back : a=(x+b)/10)
    (out : 6=(x+1)%10+(10+a)%10) :
    x=5+9*a := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega

private theorem grow_eleven_third
    (x a b c : Nat) (_hx : x≤18) (_ha : a≤1) (_hb : b≤1) (_hc : c≤1)
    (back : b=(x+c)/10)
    (out : 11=(x+a)%10+(5+9*a+b)%10) :
    x=6+9*b := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> omega

private theorem growing_one_six_eleven_five_twelve_sixth_bound
    (q : Nat → Nat) (K V : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,6,11,5,12,V]) :
    V≤12 := by
  have y0 : nextColumns q K 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have y3 : nextColumns q K 3=5 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=12 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=V := congrArg (fun xs : List Nat => xs.getD 5 0) word
  obtain ⟨q0,low1⟩ := threeBoundPrior[growing_head_small]
    (q 0) (carry q 1) (carry q (K-1)) 1 (by decide) (by decide)
    (threeBoundPrior[growing_head] q K 1 ad mode y0)
  change q 0=10 at q0
  have high1 := carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le _ _)
  have high2 := carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le _ _)
  have high3 := carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le _ _)
  have high4 := carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le _ _)
  have high5 := carry_bounded q K ad.2.2.1 (K-5) (Nat.sub_le _ _)
  have back1 := threeBoundPrior[high_transition] q K 1 ad (by omega)
  have emit1 := threeBoundPrior[growing_emission] q K 1 ad (by decide) (by omega) mode
  change nextColumns q K 1=(q 1+carry q 1)%10+(q 0+carry q (K-1))%10 at emit1
  rw [y1,q0,low1] at emit1
  have q1 := grow_six_second (q 1) (carry q (K-1)) (carry q (K-2))
    (ad.2.2.1 1 (by omega)) high1 high2 back1 emit1
  have low2 : carry q 2=carry q (K-1) := by
    change (q 1+carry q 1)/10=_
    rw [q1,low1]
    exact threeBoundPrior[affine_low_carry] 5 (carry q (K-1)) 1
      (by decide) (by decide) high1 (by decide)
  have back2 := threeBoundPrior[high_transition] q K 2 ad (by omega)
  have emit2 := threeBoundPrior[growing_emission] q K 2 ad (by decide) (by omega) mode
  change nextColumns q K 2=(q 2+carry q 2)%10+(q 1+carry q (K-2))%10 at emit2
  rw [y2,q1,low2] at emit2
  have q2 := grow_eleven_third (q 2) (carry q (K-1))
    (carry q (K-2)) (carry q (K-3))
    (ad.2.2.1 2 (by omega)) high1 high2 high3 back2 emit2
  have low3 : carry q 3=carry q (K-2) := by
    change (q 2+carry q 2)/10=_
    rw [q2,low2]
    exact threeBoundPrior[affine_low_carry] 6 (carry q (K-2)) (carry q (K-1))
      (by decide) (by decide) high2 high1
  have back3 := threeBoundPrior[high_transition] q K 3 ad (by omega)
  have emit3 := threeBoundPrior[growing_emission] q K 3 ad (by decide) (by omega) mode
  change nextColumns q K 3=(q 3+carry q 3)%10+(q 2+carry q (K-3))%10 at emit3
  rw [y3,q2,low3] at emit3
  have boundary := Actual196FourteenSourceEighteenModes.growing_five_after_six_boundary
    (carry q (K-2)) (q 3) (carry q (K-3)) (carry q (K-4))
    (by omega) (by have h:=ad.2.2.1 3 (by omega); omega) (by omega) (by omega)
    (by change (6+9*carry q (K-2)+carry q (K-3))/10=carry q (K-2)
        rw [q2] at back2
        exact back2.symm)
    emit3 back3.symm
  obtain ⟨_selected,_high3Zero,q3,_low4Scalar,high4Zero⟩ := boundary
  have low4 : carry q 4=1 := by
    change (q 3+carry q 3)/10=1
    rw [q3,low3,_selected] <;> decide
  have back4 := threeBoundPrior[high_transition] q K 4 ad (by omega)
  rw [high4Zero] at back4
  have emit4 := threeBoundPrior[growing_emission] q K 4 ad (by decide) (by omega) mode
  change nextColumns q K 4=(q 4+carry q 4)%10+(q 3+carry q (K-4))%10 at emit4
  rw [y4,q3,low4,high4Zero] at emit4
  have q4 : q 4=2 := by omega
  have low5 : carry q 5=0 := by
    change (q 4+carry q 4)/10=0
    rw [q4,low4] <;> decide
  have emit5 := threeBoundPrior[growing_emission] q K 5 ad (by decide) (by omega) mode
  change nextColumns q K 5=(q 5+carry q 5)%10+(q 4+carry q (K-5))%10 at emit5
  rw [y5,q4,low5] at emit5
  have residue := Nat.mod_lt (q 5) (by decide : 0<10)
  omega

theorem actual_one_six_eleven_five_twelve_sixth_bound
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,6,11,5,12,V]) : V≤12 := by
  have first : columnSum d W 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second : columnSum d W 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have fifth : columnSum d W 4=12 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have ad := canonical_admissible _ _ _ can
    have mirror := ad.2.2.2.1 1 (by omega)
    have index : W-1-1=4 := by omega
    rw [index,second,fifth] at mirror
    omega
  have positive := threeBoundPrior[actual_positive_clock] t W d can (by omega)
  obtain ⟨e,K,_ce,ad,_space,width,columns⟩ :=
    threeBoundPrior[actual_predecessor] t W d positive can (by omega)
  have maxWidth : W≤K+1 := by
    rw [←width]
    unfold nextWidth
    split <;> omega
  have head : nextColumns (columnSum e K) K 0=1 := (columns 0 (by omega)).trans first
  have mode : carry (columnSum e K) K=1 := by
    have bounded := carry_bounded (columnSum e K) K ad.2.2.1 K (Nat.le_refl K)
    apply Classical.byContradiction
    intro notOne
    have zero : carry (columnSum e K) K=0 := by omega
    obtain ⟨source,_low,_high⟩ := threeBoundPrior[ng_zero_zero]
      (columnSum e K 0) 1 (carry (columnSum e K) 1) (carry (columnSum e K) (K-1))
      (threeBoundPrior[ng_cell] (columnSum e K) K 0 0 0 1 ad (by omega) zero rfl
        (by simpa only [Nat.sub_zero] using zero) head)
    have nonzero := ad.2.1
    omega
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[1,6,11,5,12,V] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  exact growing_one_six_eleven_five_twelve_sixth_bound
    (columnSum e K) K V ad (by omega) mode image

private theorem ng_two_thirteen_two_twelve_five
    (q : Nat → Nat) (K V : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : carry q K=0)
    (word : wordPrefix (nextColumns q K) 6=[2,13,2,12,5,V]) :
    wordPrefix q 5=[1,6,11,5,12] ∧ carry q 5=1 ∧ carry q (K-5)=1 := by
  have y0 : nextColumns q K 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have cell0 := threeBoundPrior[ng_cell] q K 0 0 0 2 ad (by omega) mode
    rfl (by simpa only [Nat.sub_zero] using mode) y0
  obtain ⟨q0,low1,high1⟩ := threeBoundPrior[ng_0_0_2]
    (q 0) (carry q 1) (carry q (K-1)) cell0
  have y1 : nextColumns q K 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have cell1 := threeBoundPrior[ng_cell] q K 1 0 0 13 ad (by omega) mode
    low1 high1 y1
  have picked1 := threeBoundPrior[ng_zero_zero]
    (q 1) 13 (carry q 2) (carry q (K-2)) cell1
  have selected1 : q 1=6 ∧ carry q 2=0 ∧ carry q (K-2)=1 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod] using picked1
  obtain ⟨q1,low2,high2⟩ := selected1
  have y2 : nextColumns q K 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have cell2 := threeBoundPrior[ng_cell] q K 2 0 1 2 ad (by omega) mode
    low2 high2 y2
  have selected2 : q 2=11 ∧ carry q 3=1 ∧ carry q (K-3)=0 := by
    obtain ⟨_x,_a,_b,_lower,_reverse,_emit⟩ := cell2
    omega
  obtain ⟨q2,low3,high3⟩ := selected2
  have y3 : nextColumns q K 3=12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have cell3 := threeBoundPrior[ng_cell] q K 3 1 0 12 ad (by omega) mode
    low3 high3 y3
  have selected3 : q 3=5 ∧ carry q 4=0 ∧ carry q (K-4)=1 := by
    obtain ⟨_x,_a,_b,_lower,_reverse,_emit⟩ := cell3
    omega
  obtain ⟨q3,low4,high4⟩ := selected3
  have y4 : nextColumns q K 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have cell4 := threeBoundPrior[ng_cell] q K 4 0 1 5 ad (by omega) mode
    low4 high4 y4
  have selected4 : q 4=12 ∧ carry q 5=1 ∧ carry q (K-5)=1 := by
    obtain ⟨_x,_a,_b,_lower,_reverse,_emit⟩ := cell4
    omega
  obtain ⟨q4,low5,high5⟩ := selected4
  refine ⟨?_,low5,high5⟩
  change [q 0,q 1,q 2,q 3,q 4]=_
  rw [q0,q1,q2,q3,q4]

private theorem ng_five_six_six_four_eleven
    (q : Nat → Nat) (K V : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : carry q K=0)
    (word : wordPrefix (nextColumns q K) 6=[5,6,6,4,11,V]) :
    wordPrefix q 5=[2,13,2,12,5] ∧ carry q 5=0 ∧ carry q (K-5)=0 := by
  have y0 : nextColumns q K 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have cell0 := threeBoundPrior[ng_cell] q K 0 0 0 5 ad (by omega) mode
    rfl (by simpa only [Nat.sub_zero] using mode) y0
  obtain ⟨q0,low1,high1⟩ := threeBoundPrior[ng_0_0_5]
    (q 0) (carry q 1) (carry q (K-1)) cell0
  have y1 : nextColumns q K 1=6 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have cell1 := threeBoundPrior[ng_cell] q K 1 0 1 6 ad (by omega) mode
    low1 high1 y1
  have selected1 : q 1=13 ∧ carry q 2=1 ∧ carry q (K-2)=0 := by
    obtain ⟨_x,_a,_b,_lower,_reverse,_emit⟩ := cell1
    omega
  obtain ⟨q1,low2,high2⟩ := selected1
  have y2 : nextColumns q K 2=6 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have cell2 := threeBoundPrior[ng_cell] q K 2 1 0 6 ad (by omega) mode
    low2 high2 y2
  have selected2 : q 2=2 ∧ carry q 3=0 ∧ carry q (K-3)=1 := by
    obtain ⟨_x,_a,_b,_lower,_reverse,_emit⟩ := cell2
    omega
  obtain ⟨q2,low3,high3⟩ := selected2
  have y3 : nextColumns q K 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have cell3 := threeBoundPrior[ng_cell] q K 3 0 1 4 ad (by omega) mode
    low3 high3 y3
  obtain ⟨q3,low4,high4⟩ := threeBoundPrior[ng_0_1_4]
    (q 3) (carry q 4) (carry q (K-4)) cell3
  have y4 : nextColumns q K 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have cell4 := threeBoundPrior[ng_cell] q K 4 1 0 11 ad (by omega) mode
    low4 high4 y4
  obtain ⟨q4,low5,high5⟩ := threeBoundPrior[ng_1_0_11]
    (q 4) (carry q 5) (carry q (K-5)) cell4
  refine ⟨?_,low5,high5⟩
  change [q 0,q 1,q 2,q 3,q 4]=_
  rw [q0,q1,q2,q3,q4]

private theorem ng_ten_twelve_twelve_nine_three
    (q : Nat → Nat) (K V : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : carry q K=0)
    (word : wordPrefix (nextColumns q K) 6=[10,12,12,9,3,V]) :
    wordPrefix q 5=[5,6,6,4,11] ∧ carry q 5=1 ∧ carry q (K-5)=1 := by
  have y0 : nextColumns q K 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have cell0 := threeBoundPrior[ng_cell] q K 0 0 0 10 ad (by omega) mode
    rfl (by simpa only [Nat.sub_zero] using mode) y0
  have picked0 := threeBoundPrior[ng_zero_zero]
    (q 0) 10 (carry q 1) (carry q (K-1)) cell0
  have selected0 : q 0=5 ∧ carry q 1=0 ∧ carry q (K-1)=0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod] using picked0
  obtain ⟨q0,low1,high1⟩ := selected0
  have y1 : nextColumns q K 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have cell1 := threeBoundPrior[ng_cell] q K 1 0 0 12 ad (by omega) mode
    low1 high1 y1
  obtain ⟨q1,low2,high2⟩ := threeBoundPrior[ng_0_0_12]
    (q 1) (carry q 2) (carry q (K-2)) cell1
  have y2 : nextColumns q K 2=12 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have cell2 := threeBoundPrior[ng_cell] q K 2 0 0 12 ad (by omega) mode
    low2 high2 y2
  obtain ⟨q2,low3,high3⟩ := threeBoundPrior[ng_0_0_12]
    (q 2) (carry q 3) (carry q (K-3)) cell2
  have y3 : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have cell3 := threeBoundPrior[ng_cell] q K 3 0 0 9 ad (by omega) mode
    low3 high3 y3
  have picked3 := threeBoundPrior[ng_zero_zero]
    (q 3) 9 (carry q 4) (carry q (K-4)) cell3
  have selected3 : q 3=4 ∧ carry q 4=0 ∧ carry q (K-4)=1 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod] using picked3
  obtain ⟨q3,low4,high4⟩ := selected3
  have y4 : nextColumns q K 4=3 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have cell4 := threeBoundPrior[ng_cell] q K 4 0 1 3 ad (by omega) mode
    low4 high4 y4
  obtain ⟨q4,low5,high5⟩ := threeBoundPrior[ng_0_1_3]
    (q 4) (carry q 5) (carry q (K-5)) cell4
  refine ⟨?_,low5,high5⟩
  change [q 0,q 1,q 2,q 3,q 4]=_
  rw [q0,q1,q2,q3,q4]

private theorem growing_two_thirteen_impossible
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 2≤K)
    (mode : carry q K=1)
    (first : nextColumns q K 0=2) (second : nextColumns q K 1=13) : False := by
  obtain ⟨q0,_low1⟩ := threeBoundPrior[growing_head_small]
    (q 0) (carry q 1) (carry q (K-1)) 2 (by decide) (by decide)
    (threeBoundPrior[growing_head] q K 2 ad mode first)
  change q 0=11 at q0
  have high1 := carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le _ _)
  have emission := threeBoundPrior[growing_emission] q K 1 ad (by decide) (by omega) mode
  change nextColumns q K 1=(q 1+carry q 1)%10+(q 0+carry q (K-1))%10 at emission
  rw [second,q0] at emission
  have residue := Nat.mod_lt (q 1+carry q 1) (by decide : 0<10)
  omega

theorem actual_two_thirteen_two_twelve_five_sixth_bound
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,13,2,12,5,V]) : V≤6 := by
  have positive := threeBoundPrior[actual_positive_clock] t W d can (by omega)
  obtain ⟨e,K,ce,ad,space,width,columns⟩ :=
    threeBoundPrior[actual_predecessor] t W d positive can (by omega)
  have first : columnSum d W 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second : columnSum d W 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have mode : carry (columnSum e K) K=0 := by
    have bounded := carry_bounded (columnSum e K) K ad.2.2.1 K (Nat.le_refl K)
    apply Classical.byContradiction
    intro notZero
    have one : carry (columnSum e K) K=1 := by omega
    exact growing_two_thirteen_impossible (columnSum e K) K ad (by omega) one
      ((columns 0 (by omega)).trans first) ((columns 1 (by omega)).trans second)
  have sameWidth : K=W := by simpa only [nextWidth,if_pos mode] using width
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[2,13,2,12,5,V] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  obtain ⟨source,low5,high5⟩ :=
    ng_two_thirteen_two_twelve_five (columnSum e K) K V ad (by omega) mode image
  have source6 : wordPrefix (columnSum e K) 6=
      [1,6,11,5,12,columnSum e K 5] := by
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
      columnSum e K 3,columnSum e K 4,columnSum e K 5]=_
    have appended := congrArg (fun xs : List Nat => xs++[columnSum e K 5]) source
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
      columnSum e K 3,columnSum e K 4,columnSum e K 5]=_ at appended
    exact appended
  have bound := actual_one_six_eleven_five_twelve_sixth_bound
    (t-1) K (columnSum e K 5) e (by omega) ce source6
  have y5 : nextColumns (columnSum e K) K 5=V :=
    congrArg (fun xs : List Nat => xs.getD 5 0) image
  have cell := threeBoundPrior[ng_cell] (columnSum e K) K 5 1 1 V
    ad (by omega) mode low5 high5 y5
  obtain ⟨_x,_a,_b,_lower,_reverse,_emission⟩ := cell
  omega

private theorem grow_six_after_fourteen
    (x a b : Nat) (_hx : x≤18) (_ha : a≤1) (_hb : b≤1)
    (back : a=(x+b)/10)
    (out : 6=(x+1)%10+(14+a)%10) :
    x=1+9*a := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega

private theorem grow_six_after_affine_one
    (x a b c : Nat) (_hx : x≤18) (_ha : a≤1) (_hb : b≤1) (_hc : c≤1)
    (back : b=(x+c)/10)
    (out : 6=(x+a)%10+(1+9*a+b)%10) :
    x=5+9*b := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> omega

private theorem grow_four_after_affine_five
    (x b c n : Nat) (_hx : x≤18) (_hb : b≤1) (_hc : c≤1) (_hn : n≤1)
    (back : c=(x+n)/10)
    (out : 4=(x+b)%10+(5+9*b+c)%10) :
    b=1 ∧ c=0 ∧ x=9 ∧ n=0 := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> omega

private theorem growing_five_six_six_four_eleven_sixth_bound
    (q : Nat → Nat) (K V : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[5,6,6,4,11,V]) :
    V≤11 := by
  have y0 : nextColumns q K 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have y3 : nextColumns q K 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=11 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=V := congrArg (fun xs : List Nat => xs.getD 5 0) word
  obtain ⟨q0,low1⟩ := threeBoundPrior[growing_head_small]
    (q 0) (carry q 1) (carry q (K-1)) 5 (by decide) (by decide)
    (threeBoundPrior[growing_head] q K 5 ad mode y0)
  change q 0=14 at q0
  have high1 := carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le _ _)
  have high2 := carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le _ _)
  have high3 := carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le _ _)
  have high4 := carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le _ _)
  have high5 := carry_bounded q K ad.2.2.1 (K-5) (Nat.sub_le _ _)
  have back1 := threeBoundPrior[high_transition] q K 1 ad (by omega)
  have emit1 := threeBoundPrior[growing_emission] q K 1 ad (by decide) (by omega) mode
  change nextColumns q K 1=(q 1+carry q 1)%10+(q 0+carry q (K-1))%10 at emit1
  rw [y1,q0,low1] at emit1
  have q1 := grow_six_after_fourteen (q 1) (carry q (K-1)) (carry q (K-2))
    (ad.2.2.1 1 (by omega)) high1 high2 back1 emit1
  have low2 : carry q 2=carry q (K-1) := by
    change (q 1+carry q 1)/10=_
    rw [q1,low1]
    exact threeBoundPrior[affine_low_carry] 1 (carry q (K-1)) 1
      (by decide) (by decide) high1 (by decide)
  have back2 := threeBoundPrior[high_transition] q K 2 ad (by omega)
  have emit2 := threeBoundPrior[growing_emission] q K 2 ad (by decide) (by omega) mode
  change nextColumns q K 2=(q 2+carry q 2)%10+(q 1+carry q (K-2))%10 at emit2
  rw [y2,q1,low2] at emit2
  have q2 := grow_six_after_affine_one (q 2) (carry q (K-1))
    (carry q (K-2)) (carry q (K-3))
    (ad.2.2.1 2 (by omega)) high1 high2 high3 back2 emit2
  have low3 : carry q 3=carry q (K-2) := by
    change (q 2+carry q 2)/10=_
    rw [q2,low2]
    exact threeBoundPrior[affine_low_carry] 5 (carry q (K-2)) (carry q (K-1))
      (by decide) (by decide) high2 high1
  have back3 := threeBoundPrior[high_transition] q K 3 ad (by omega)
  have emit3 := threeBoundPrior[growing_emission] q K 3 ad (by decide) (by omega) mode
  change nextColumns q K 3=(q 3+carry q 3)%10+(q 2+carry q (K-3))%10 at emit3
  rw [y3,q2,low3] at emit3
  obtain ⟨selected,_high3Zero,q3,high4Zero⟩ :=
    grow_four_after_affine_five (q 3) (carry q (K-2))
      (carry q (K-3)) (carry q (K-4))
      (ad.2.2.1 3 (by omega)) high2 high3 high4 back3 emit3
  have low4 : carry q 4=1 := by
    change (q 3+carry q 3)/10=1
    rw [q3,low3,selected] <;> decide
  have back4 := threeBoundPrior[high_transition] q K 4 ad (by omega)
  rw [high4Zero] at back4
  have emit4 := threeBoundPrior[growing_emission] q K 4 ad (by decide) (by omega) mode
  change nextColumns q K 4=(q 4+carry q 4)%10+(q 3+carry q (K-4))%10 at emit4
  rw [y4,q3,low4,high4Zero] at emit4
  have q4 : q 4=1 := by omega
  have low5 : carry q 5=0 := by
    change (q 4+carry q 4)/10=0
    rw [q4,low4] <;> decide
  have emit5 := threeBoundPrior[growing_emission] q K 5 ad (by decide) (by omega) mode
  change nextColumns q K 5=(q 5+carry q 5)%10+(q 4+carry q (K-5))%10 at emit5
  rw [y5,q4,low5] at emit5
  have residue := Nat.mod_lt (q 5) (by decide : 0<10)
  omega

theorem actual_five_six_six_four_eleven_sixth_bound
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,6,6,4,11,V]) : V≤13 := by
  have second : columnSum d W 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have fifth : columnSum d W 4=11 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have ad := canonical_admissible _ _ _ can
    have mirror := ad.2.2.2.1 1 (by omega)
    have index : W-1-1=4 := by omega
    rw [index,second,fifth] at mirror
    omega
  have positive := threeBoundPrior[actual_positive_clock] t W d can (by omega)
  obtain ⟨e,K,ce,ad,_space,width,columns⟩ :=
    threeBoundPrior[actual_predecessor] t W d positive can (by omega)
  have maxWidth : W≤K+1 := by
    rw [←width]
    unfold nextWidth
    split <;> omega
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[5,6,6,4,11,V] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  by_cases mode : carry (columnSum e K) K=0
  · obtain ⟨source,low5,high5⟩ :=
      ng_five_six_six_four_eleven (columnSum e K) K V ad (by omega) mode image
    have source6 : wordPrefix (columnSum e K) 6=
        [2,13,2,12,5,columnSum e K 5] := by
      change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
        columnSum e K 3,columnSum e K 4,columnSum e K 5]=_
      have appended := congrArg (fun xs : List Nat => xs++[columnSum e K 5]) source
      change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
        columnSum e K 3,columnSum e K 4,columnSum e K 5]=_ at appended
      exact appended
    have bound := actual_two_thirteen_two_twelve_five_sixth_bound
      (t-1) K (columnSum e K 5) e (by omega) ce source6
    have y5 : nextColumns (columnSum e K) K 5=V :=
      congrArg (fun xs : List Nat => xs.getD 5 0) image
    have cell := threeBoundPrior[ng_cell] (columnSum e K) K 5 0 0 V
      ad (by omega) mode low5 high5 y5
    obtain ⟨_x,_a,_b,_lower,_reverse,_emission⟩ := cell
    omega
  · have bounded := carry_bounded (columnSum e K) K ad.2.2.1 K (Nat.le_refl K)
    have one : carry (columnSum e K) K=1 := by omega
    have bound := growing_five_six_six_four_eleven_sixth_bound
      (columnSum e K) K V ad (by omega) one image
    omega

theorem actual_ten_twelve_twelve_nine_three_sixth_bound
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,12,12,9,3,V]) : V≤8 := by
  have positive := threeBoundPrior[actual_positive_clock] t W d can (by omega)
  obtain ⟨e,K,ce,ad,space,width,columns⟩ :=
    threeBoundPrior[actual_predecessor] t W d positive can (by omega)
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[10,12,12,9,3,V] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  have image4 := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[10,12,12,9] at image4
  have mode :=
    Actual196TwoFourteenOuterOneZero.five_family_ten_large_second_nongrowing
      12 12 9 (by decide) (columnSum e K) K ad space image4
  have sameWidth : K=W := by simpa only [nextWidth,if_pos mode] using width
  obtain ⟨source,low5,high5⟩ :=
    ng_ten_twelve_twelve_nine_three (columnSum e K) K V ad (by omega) mode image
  have source6 : wordPrefix (columnSum e K) 6=
      [5,6,6,4,11,columnSum e K 5] := by
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
      columnSum e K 3,columnSum e K 4,columnSum e K 5]=_
    have appended := congrArg (fun xs : List Nat => xs++[columnSum e K 5]) source
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
      columnSum e K 3,columnSum e K 4,columnSum e K 5]=_ at appended
    exact appended
  have bound := actual_five_six_six_four_eleven_sixth_bound
    (t-1) K (columnSum e K 5) e (by omega) ce source6
  have y5 : nextColumns (columnSum e K) K 5=V :=
    congrArg (fun xs : List Nat => xs.getD 5 0) image
  have cell := threeBoundPrior[ng_cell] (columnSum e K) K 5 1 1 V
    ad (by omega) mode low5 high5 y5
  obtain ⟨_x,_a,_b,_lower,_reverse,_emission⟩ := cell
  omega

#print axioms actual_one_six_eleven_five_twelve_sixth_bound
#print axioms actual_two_thirteen_two_twelve_five_sixth_bound
#print axioms actual_five_six_six_four_eleven_sixth_bound
#print axioms actual_ten_twelve_twelve_nine_three_sixth_bound
end P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
