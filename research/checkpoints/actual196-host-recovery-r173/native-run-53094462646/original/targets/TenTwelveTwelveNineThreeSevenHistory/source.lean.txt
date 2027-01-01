import Lean.PrivateName
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound

/-! SOURCE_ONLY_UNCOMPILED. Exact retained terminal history.
The actual [10,12,12,9,3,7] branch is extended using prior bounds;
the two possible second-column bits of its fourth predecessor remain. -/
namespace P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSevenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "retainedPrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "retainedCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem ng_selected_seven
    (x a b : Nat)
    (cell : retainedPrior[NgCell] x 1 1 7 a b) : x=13 ∧ a=1 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lower,_reverse,_emission⟩ := cell
  omega

private theorem ng_selected_thirteen
    (x a b : Nat)
    (cell : retainedPrior[NgCell] x 0 0 13 a b) : x=6 ∧ a=0 ∧ b=1 := by
  simpa only [Nat.reduceDiv,Nat.reduceMod] using
    retainedPrior[ng_zero_zero] x 13 a b cell

private theorem ng_selected_six
    (x a b : Nat)
    (cell : retainedPrior[NgCell] x 1 1 6 a b) : x=12 ∧ a=1 ∧ b=1 := by
  obtain ⟨_x,_a,_b,_lower,_reverse,_emission⟩ := cell
  omega

private theorem exact_growing_one_six_eleven_five_twelve_twelve
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,6,11,5,12,12]) :
    ∃ a : Nat, a≤1 ∧
      wordPrefix q 6=[10,5+9*a,15,9,2,9] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6]=
        [0,1,a,1,1,0,0] ∧
      [carry q K,carry q (K-1),carry q (K-2),carry q (K-3),
        carry q (K-4),carry q (K-5),carry q (K-6)]=[1,a,1,0,0,1,1] := by
  have y0 : nextColumns q K 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have y3 : nextColumns q K 3=5 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=12 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  obtain ⟨q0,low1⟩ := retainedPrior[growing_head_small]
    (q 0) (carry q 1) (carry q (K-1)) 1 (by decide) (by decide)
    (retainedPrior[growing_head] q K 1 ad mode y0)
  change q 0=10 at q0
  have high1 := carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le _ _)
  have high2 := carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le _ _)
  have high3 := carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le _ _)
  have high4 := carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le _ _)
  have high5 := carry_bounded q K ad.2.2.1 (K-5) (Nat.sub_le _ _)
  have back1 := retainedPrior[high_transition] q K 1 ad (by omega)
  have emit1 := retainedPrior[growing_emission] q K 1 ad (by decide) (by omega) mode
  change nextColumns q K 1=(q 1+carry q 1)%10+(q 0+carry q (K-1))%10 at emit1
  rw [y1,q0,low1] at emit1
  have q1 := retainedCore[grow_six_second] (q 1) (carry q (K-1)) (carry q (K-2))
    (ad.2.2.1 1 (by omega)) high1 high2 back1 emit1
  have low2 : carry q 2=carry q (K-1) := by
    change (q 1+carry q 1)/10=_
    rw [q1,low1]
    exact retainedPrior[affine_low_carry] 5 (carry q (K-1)) 1
      (by decide) (by decide) high1 (by decide)
  have back2 := retainedPrior[high_transition] q K 2 ad (by omega)
  have emit2 := retainedPrior[growing_emission] q K 2 ad (by decide) (by omega) mode
  change nextColumns q K 2=(q 2+carry q 2)%10+(q 1+carry q (K-2))%10 at emit2
  rw [y2,q1,low2] at emit2
  have q2 := retainedCore[grow_eleven_third] (q 2) (carry q (K-1))
    (carry q (K-2)) (carry q (K-3))
    (ad.2.2.1 2 (by omega)) high1 high2 high3 back2 emit2
  have low3 : carry q 3=carry q (K-2) := by
    change (q 2+carry q 2)/10=_
    rw [q2,low2]
    exact retainedPrior[affine_low_carry] 6 (carry q (K-2)) (carry q (K-1))
      (by decide) (by decide) high2 high1
  have back3 := retainedPrior[high_transition] q K 3 ad (by omega)
  have emit3 := retainedPrior[growing_emission] q K 3 ad (by decide) (by omega) mode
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
  have back4 := retainedPrior[high_transition] q K 4 ad (by omega)
  rw [high4Zero] at back4
  have emit4 := retainedPrior[growing_emission] q K 4 ad (by decide) (by omega) mode
  change nextColumns q K 4=(q 4+carry q 4)%10+(q 3+carry q (K-4))%10 at emit4
  rw [y4,q3,low4,high4Zero] at emit4
  have q4 : q 4=2 := by omega
  have low5 : carry q 5=0 := by
    change (q 4+carry q 4)/10=0
    rw [q4,low4] <;> decide
  have high6 := carry_bounded q K ad.2.2.1 (K-6) (Nat.sub_le _ _)
  have back5 := retainedPrior[high_transition] q K 5 ad (by omega)
  have emit5 := retainedPrior[growing_emission] q K 5 ad (by decide) (by omega) mode
  change nextColumns q K 5=(q 5+carry q 5)%10+(q 4+carry q (K-5))%10 at emit5
  rw [y5,q4,low5] at emit5
  have q5Bound := ad.2.2.1 5 (by omega)
  have selected : q 5=9 ∧ carry q (K-5)=1 ∧ carry q (K-6)=1 := by omega
  obtain ⟨q5,high5One,high6One⟩ := selected
  have low6 : carry q 6=0 := by
    change (q 5+carry q 5)/10=0
    rw [q5,low5] <;> decide
  have q2Exact : q 2=15 := by omega
  have low3One : carry q 3=1 := by omega
  refine ⟨carry q (K-1),high1,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [q0,q1,q2Exact,q3,q4,q5] <;> rfl
  · change [0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6]=_
    rw [low1,low2,low3One,low4,low5,low6] <;> rfl
  · rw [mode,_selected,_high3Zero,high4Zero,high5One,high6One] <;> rfl

macro "retainedGap[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let declaration := `Direct196Overflow.ZeroGapASecondActual ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

def SevenEarlierHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ 4≤t ∧ 7≤W ∧
  wordPrefix (columnSum d W) 6=[10,12,12,9,3,7] ∧
  ∃ p q r s : Nat → Nat, ∃ M a : Nat,
    Canonical (orbit 196 (t-1)) p W ∧
    Canonical (orbit 196 (t-2)) q W ∧
    Canonical (orbit 196 (t-3)) r W ∧
    Canonical (orbit 196 (t-4)) s M ∧
    Admissible W (columnSum p W) ∧ Admissible W (columnSum q W) ∧
    Admissible W (columnSum r W) ∧ Admissible M (columnSum s M) ∧
    6≤M ∧ M+1=W ∧ a≤1 ∧
    carry (columnSum p W) W=0 ∧ carry (columnSum q W) W=0 ∧
    carry (columnSum r W) W=0 ∧ carry (columnSum s M) M=1 ∧
    nextWidth (columnSum p W) W=W ∧ nextWidth (columnSum q W) W=W ∧
    nextWidth (columnSum r W) W=W ∧ nextWidth (columnSum s M) M=W ∧
    (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum d W i) ∧
    (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
    (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
    (∀ i, i<W → nextColumns (columnSum s M) M i=columnSum r W i) ∧
    wordPrefix (columnSum p W) 6=[5,6,6,4,11,13] ∧
    wordPrefix (columnSum q W) 6=[2,13,2,12,5,6] ∧
    wordPrefix (columnSum r W) 6=[1,6,11,5,12,12] ∧
    wordPrefix (columnSum s M) 6=[10,5+9*a,15,9,2,9] ∧
    carry (columnSum p W) 6=1 ∧ carry (columnSum p W) (W-6)=0 ∧
    carry (columnSum q W) 6=0 ∧ carry (columnSum q W) (W-6)=1 ∧
    carry (columnSum r W) 6=1 ∧ carry (columnSum r W) (W-6)=1 ∧
    [carry (columnSum s M) 0,carry (columnSum s M) 1,carry (columnSum s M) 2,
      carry (columnSum s M) 3,carry (columnSum s M) 4,carry (columnSum s M) 5,
      carry (columnSum s M) 6]=[0,1,a,1,1,0,0] ∧
    [carry (columnSum s M) M,carry (columnSum s M) (M-1),carry (columnSum s M) (M-2),
      carry (columnSum s M) (M-3),carry (columnSum s M) (M-4),
      carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]=[1,a,1,0,0,1,1]

theorem actual_ten_twelve_twelve_nine_three_seven_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,12,12,9,3,7]) :
    SevenEarlierHistory t W d := by
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have ad := canonical_admissible _ _ _ can
    have first : columnSum d W 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have sixth : columnSum d W 5=7 := congrArg (fun xs : List Nat => xs.getD 5 0) word
    have mirror := ad.2.2.2.1 0 (by omega)
    have index : W-1-0=5 := by omega
    rw [index,first,sixth] at mirror
    omega
  have positive := retainedPrior[actual_positive_clock] t W d can (by omega)
  obtain ⟨p,P,canP,adP,spaceP,widthP,mapP⟩ :=
    retainedPrior[actual_predecessor] t W d positive can (by omega)
  have imageP : wordPrefix (nextColumns (columnSum p P) P) 6=[10,12,12,9,3,7] :=
    (retainedGap[prefix_congr] (nextColumns (columnSum p P) P)
      (columnSum d W) W 6 room mapP).trans word
  have imageP4 := congrArg (fun xs : List Nat => xs.take 4) imageP
  change wordPrefix (nextColumns (columnSum p P) P) 4=[10,12,12,9] at imageP4
  have modeP := Actual196TwoFourteenOuterOneZero.five_family_ten_large_second_nongrowing
    12 12 9 (by decide) (columnSum p P) P adP spaceP imageP4
  have sameP : P=W := by simpa only [nextWidth,if_pos modeP] using widthP
  subst P
  obtain ⟨sourceP5,pL5,pH5⟩ :=
    retainedCore[ng_ten_twelve_twelve_nine_three] (columnSum p W) W 7 adP room modeP imageP
  have pOut5 : nextColumns (columnSum p W) W 5=7 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) imageP
  obtain ⟨p5,pL6,pH6⟩ := ng_selected_seven
    (columnSum p W 5) (carry (columnSum p W) 6) (carry (columnSum p W) (W-6))
    (retainedPrior[ng_cell] (columnSum p W) W 5 1 1 7 adP (by omega)
      modeP pL5 pH5 pOut5)
  have sourceP : wordPrefix (columnSum p W) 6=[5,6,6,4,11,13] := by
    change [columnSum p W 0,columnSum p W 1,columnSum p W 2,
      columnSum p W 3,columnSum p W 4,columnSum p W 5]=_
    have appended := congrArg (fun xs : List Nat => xs++[columnSum p W 5]) sourceP5
    simpa only [p5] using appended
  have positiveP := retainedPrior[actual_positive_clock] (t-1) W p canP (by omega)
  obtain ⟨q,Q,canQ,adQ,_spaceQ,widthQ,mapQ⟩ :=
    retainedPrior[actual_predecessor] (t-1) W p positiveP canP (by omega)
  have time2 : (t-1)-1=t-2 := by omega
  rw [time2] at canQ
  have imageQ : wordPrefix (nextColumns (columnSum q Q) Q) 6=[5,6,6,4,11,13] :=
    (retainedGap[prefix_congr] (nextColumns (columnSum q Q) Q)
      (columnSum p W) W 6 room mapQ).trans sourceP
  have modeQ : carry (columnSum q Q) Q=0 := by
    apply Classical.byContradiction
    intro notZero
    have bounded := carry_bounded (columnSum q Q) Q adQ.2.2.1 Q (Nat.le_refl Q)
    have one : carry (columnSum q Q) Q=1 := by omega
    have maxWidth : W≤Q+1 := by
      rw [←widthQ]
      unfold nextWidth
      split <;> omega
    have impossible := retainedCore[growing_five_six_six_four_eleven_sixth_bound]
      (columnSum q Q) Q 13 adQ (by omega) one imageQ
    omega
  have sameQ : Q=W := by simpa only [nextWidth,if_pos modeQ] using widthQ
  subst Q
  obtain ⟨sourceQ5,qL5,qH5⟩ :=
    retainedCore[ng_five_six_six_four_eleven] (columnSum q W) W 13 adQ room modeQ imageQ
  have qOut5 : nextColumns (columnSum q W) W 5=13 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) imageQ
  obtain ⟨q5,qL6,qH6⟩ := ng_selected_thirteen
    (columnSum q W 5) (carry (columnSum q W) 6) (carry (columnSum q W) (W-6))
    (retainedPrior[ng_cell] (columnSum q W) W 5 0 0 13 adQ (by omega)
      modeQ qL5 qH5 qOut5)
  have sourceQ : wordPrefix (columnSum q W) 6=[2,13,2,12,5,6] := by
    change [columnSum q W 0,columnSum q W 1,columnSum q W 2,
      columnSum q W 3,columnSum q W 4,columnSum q W 5]=_
    have appended := congrArg (fun xs : List Nat => xs++[columnSum q W 5]) sourceQ5
    simpa only [q5] using appended
  have positiveQ := retainedPrior[actual_positive_clock] (t-2) W q canQ (by omega)
  obtain ⟨r,R,canR,adR,spaceR,widthR,mapR⟩ :=
    retainedPrior[actual_predecessor] (t-2) W q positiveQ canQ (by omega)
  have time3 : (t-2)-1=t-3 := by omega
  rw [time3] at canR
  have imageR : wordPrefix (nextColumns (columnSum r R) R) 6=[2,13,2,12,5,6] :=
    (retainedGap[prefix_congr] (nextColumns (columnSum r R) R)
      (columnSum q W) W 6 room mapR).trans sourceQ
  have modeR : carry (columnSum r R) R=0 := by
    apply Classical.byContradiction
    intro notZero
    have bounded := carry_bounded (columnSum r R) R adR.2.2.1 R (Nat.le_refl R)
    have one : carry (columnSum r R) R=1 := by omega
    have first : nextColumns (columnSum r R) R 0=2 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) imageR
    have second : nextColumns (columnSum r R) R 1=13 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) imageR
    exact retainedCore[growing_two_thirteen_impossible]
      (columnSum r R) R adR (by omega) one first second
  have sameR : R=W := by simpa only [nextWidth,if_pos modeR] using widthR
  subst R
  obtain ⟨sourceR5,rL5,rH5⟩ :=
    retainedCore[ng_two_thirteen_two_twelve_five] (columnSum r W) W 6 adR room modeR imageR
  have rOut5 : nextColumns (columnSum r W) W 5=6 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) imageR
  obtain ⟨r5,rL6,rH6⟩ := ng_selected_six
    (columnSum r W 5) (carry (columnSum r W) 6) (carry (columnSum r W) (W-6))
    (retainedPrior[ng_cell] (columnSum r W) W 5 1 1 6 adR (by omega)
      modeR rL5 rH5 rOut5)
  have sourceR : wordPrefix (columnSum r W) 6=[1,6,11,5,12,12] := by
    change [columnSum r W 0,columnSum r W 1,columnSum r W 2,
      columnSum r W 3,columnSum r W 4,columnSum r W 5]=_
    have appended := congrArg (fun xs : List Nat => xs++[columnSum r W 5]) sourceR5
    simpa only [r5] using appended
  have positiveR := retainedPrior[actual_positive_clock] (t-3) W r canR (by omega)
  obtain ⟨s,M,canS,adS,spaceS,widthS,mapS⟩ :=
    retainedPrior[actual_predecessor] (t-3) W r positiveR canR (by omega)
  have time4 : (t-3)-1=t-4 := by omega
  rw [time4] at canS
  have imageS : wordPrefix (nextColumns (columnSum s M) M) 6=[1,6,11,5,12,12] :=
    (retainedGap[prefix_congr] (nextColumns (columnSum s M) M)
      (columnSum r W) W 6 room mapS).trans sourceR
  have notZeroS : ¬carry (columnSum s M) M=0 := by
    intro zero
    have first : nextColumns (columnSum s M) M 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) imageS
    obtain ⟨head,_low,_high⟩ := retainedPrior[ng_zero_zero]
      (columnSum s M 0) 1 (carry (columnSum s M) 1) (carry (columnSum s M) (M-1))
      (retainedPrior[ng_cell] (columnSum s M) M 0 0 0 1 adS (by omega)
        zero rfl (by simpa only [Nat.sub_zero] using zero) first)
    have nonzero := adS.2.1
    omega
  have modeS : carry (columnSum s M) M=1 := by
    have bounded := carry_bounded (columnSum s M) M adS.2.2.1 M (Nat.le_refl M)
    omega
  have sameM : M+1=W := by simpa only [nextWidth,if_neg notZeroS] using widthS
  obtain ⟨a,aBound,sourceS,lowS,highS⟩ :=
    exact_growing_one_six_eleven_five_twelve_twelve
      (columnSum s M) M adS (by omega) modeS imageS
  exact ⟨can,room,by omega,wide,word,p,q,r,s,M,a,
    canP,canQ,canR,canS,adP,adQ,adR,adS,by omega,sameM,aBound,
    modeP,modeQ,modeR,modeS,widthP,widthQ,widthR,widthS,
    mapP,mapQ,mapR,mapS,sourceP,sourceQ,sourceR,sourceS,
    pL6,pH6,qL6,qH6,rL6,rH6,lowS,highS⟩

#print axioms actual_ten_twelve_twelve_nine_three_seven_history
end P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSevenHistory
