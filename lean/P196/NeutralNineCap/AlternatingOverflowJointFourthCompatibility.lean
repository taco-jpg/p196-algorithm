import P196.NeutralNineCap.AlternatingOverflowEventualFourthRecurrence

/-!
Exact joint/fourth compatibility on the SAME original iterPairs history.
The imported fourth recurrence supplies the derived width and actual
width-4 carry bounds. This module adds only the actual width-3 carry
identities and the literal accepted jointStep/cycleNext compatibility.
It selects no phase-dependent value for the second reflected carry.
-/
namespace NeutralNineCap.AlternatingOverflowJointFourthCompatibility

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteHeadWindow
open NeutralNineCap.AlternatingOverflowSecondCore
open NeutralNineCap.AlternatingOverflowEventualJointCycle
open NeutralNineCap.AlternatingOverflowFourthCoefficient
open NeutralNineCap.AlternatingOverflowEventualFourthRecurrence

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem iterPairs_shift (L : Nat) (q : Nat→Nat) (s t : Nat) :
    iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t=iterPairs q L (s+t) := by
  induction t with
  | zero => simp only [iterPairs,Nat.add_zero]
  | succ t ih =>
    rw [Nat.add_succ]
    exact congrArg (fun z : Nat×(Nat→Nat) =>
      (nextWidth z.2 z.1,nextColumns z.2 z.1)) ih

/-- The fourth recurrence is compatible with the preceding joint
transition on this SAME actual pair. Its width-3 inputs are the carries
determined by the fourth coefficient and actual width-4 ports.
The original joint cycle supplies the indicated next q1/q2 pair. -/
theorem infinite_alternation_eventual_joint_fourth_compatibility
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) :
    let S := iterPairs q L (2*(n+1))
    let Q := nextColumns S.2 S.1
    let u := carry S.2 (S.1-4)
    let v := carry Q (S.1-4)
    let d := (S.2 3+u)/10
    let Y := 2*S.2 3+(S.2 2+1)/10+u-
      10*((S.2 3+(S.2 2+1)/10)/10+d)
    let e := (Y+v)/10
    4≤S.1 ∧
      nextWidth S.2 S.1=S.1 ∧
      nextWidth Q S.1=S.1+1 ∧
      S.2 3≤18 ∧ u≤1 ∧ v≤1 ∧
      NeutralNineCap.AlternatingOverflowJointRank.cycle (S.2 1,S.2 2)=true ∧
      Q 3=Y ∧
      carry S.2 (S.1-3)=d ∧
      carry Q (S.1-3)=e ∧
      (iterPairs q L (2*(n+2))).1=S.1+1 ∧
      ((iterPairs q L (2*(n+2))).2 1,(iterPairs q L (2*(n+2))).2 2)=
        NeutralNineCap.AlternatingOverflowJointStep.jointStep
          (S.2 1) (S.2 2) d e ∧
      NeutralNineCap.AlternatingOverflowJointStep.jointStep
          (S.2 1) (S.2 2) d e=
        NeutralNineCap.AlternatingOverflowJointRank.cycleNext (S.2 1,S.2 2) ∧
      (iterPairs q L (2*(n+2))).2 3=
        fourthStep (S.2 1) (S.2 2) (S.2 3) u v := by
  let S := iterPairs q L (2*(n+1))
  let Q := nextColumns S.2 S.1
  let u := carry S.2 (S.1-4)
  let v := carry Q (S.1-4)
  let d := (S.2 3+u)/10
  let Y := 2*S.2 3+(S.2 2+1)/10+u-
    10*((S.2 3+(S.2 2+1)/10)/10+d)
  let e := (Y+v)/10
  have hbase := infinite_alternation_eventual_fourth_recurrence L q hAd hclock n hn
  change 4≤S.1 ∧ nextWidth S.2 S.1=S.1 ∧ nextWidth Q S.1=S.1+1 ∧
    u≤1 ∧ v≤1 ∧ (iterPairs q L (2*(n+2))).1=S.1+1 ∧
    (iterPairs q L (2*(n+2))).2 3=fourthStep (S.2 1) (S.2 2) (S.2 3) u v at hbase
  rcases hbase with ⟨hL,hflatWidth,hgrowWidth,hu,hv,hnextWidth,hfourth⟩
  have hS : Admissible S.1 S.2 :=
    CarryHistory.iterPairs_admissible q L (2*(n+1)) hAd
  have hy : S.2 3≤18 := hS.2.2.1 3 (by omega)
  have clockAt (i : Nat) :
      carry (iterPairs S.2 S.1 i).2 (iterPairs S.2 S.1 i).1=i%2 := by
    change carry (iterPairs (iterPairs q L (2*(n+1))).2
      (iterPairs q L (2*(n+1))).1 i).2
      (iterPairs (iterPairs q L (2*(n+1))).2
        (iterPairs q L (2*(n+1))).1 i).1=i%2
    rw [iterPairs_shift]
    simpa [Nat.add_mod,Nat.mul_mod] using hclock (2*(n+1)+i)
  have hcycle := infinite_alternation_eventual_first_three_cycle L q hAd hclock n hn
  have hhead : S.2 0=8 := hcycle.1
  have hc : NeutralNineCap.AlternatingOverflowJointRank.cycle (S.2 1,S.2 2)=true :=
    hcycle.2.1
  have hcore : SecondCore (S.2 1) :=
    (infinite_alternation_second_core L q hAd hclock n).1
  have hsecond : 10≤S.2 1 := by
    unfold SecondCore at hcore
    omega
  have hheadPair := nine_clock_values_force_initial_pair S.1 S.2 hS
    (clockAt 0) (clockAt 1) (clockAt 2)
    (clockAt 3) (clockAt 4) (clockAt 5)
    (clockAt 6) (clockAt 7) (clockAt 8)
  have hback : carry S.2 (S.1-1)=1 := hheadPair.2.2
  have hflat : carry S.2 S.1=0 := clockAt 0
  have hgrow : carry Q S.1=1 := by
    have h1 := clockAt 1
    change carry Q (nextWidth S.2 S.1)=1 at h1
    simpa only [hflatWidth] using h1
  have hQ : Admissible S.1 Q := by
    simpa only [hflatWidth] using
      NormalizationBridge.admissible_next S.2 S.1 hS
  have hc1 : carry S.2 1=0 := by
    change (S.2 0+0)/10=0
    rw [hhead]
  have ha : S.2 1≤18 := hS.2.2.1 1 (by omega)
  have hc2 : carry S.2 2=1 := by
    change (S.2 1+carry S.2 1)/10=1
    rw [hc1]
    omega
  have hc3 : carry S.2 3=(S.2 2+1)/10 := by
    change (S.2 2+carry S.2 2)/10=(S.2 2+1)/10
    rw [hc2]
  have hc4 : carry S.2 4=(S.2 3+(S.2 2+1)/10)/10 := by
    change (S.2 3+carry S.2 3)/10=(S.2 3+(S.2 2+1)/10)/10
    rw [hc3]
  have hs : S.1-1-3=S.1-4 := by omega
  have hd : carry S.2 (S.1-3)=d := by
    simpa only [hs] using
      (folded_carry_transition S.2 S.1 3 (by omega) hS.2.2.2.1).2
  have hYeq : Q 3+10*((S.2 3+(S.2 2+1)/10)/10+d)=
      2*S.2 3+(S.2 2+1)/10+u := by
    have he := next_column_no_overflow S.2 S.1 3
      (by omega) hS.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc3,hc4,hs,hd] using he
  have hY : Q 3=Y := by
    change Q 3=2*S.2 3+(S.2 2+1)/10+u-
      10*((S.2 3+(S.2 2+1)/10)/10+d)
    omega
  have he : carry Q (S.1-3)=e := by
    simpa only [hs,hY] using
      (folded_carry_transition Q S.1 3 (by omega) hQ.2.2.2.1).2
  have hjoint : (nextColumns Q S.1 1,nextColumns Q S.1 2)=
      NeutralNineCap.AlternatingOverflowJointStep.jointStep
        (S.2 1) (S.2 2) (carry S.2 (S.1-3)) (carry Q (S.1-3)) :=
    NeutralNineCap.AlternatingOverflowJointStep.actual_pair_joint_step
      S.1 S.2 hS hhead hsecond hback hflat hgrow
  have hj : (nextColumns Q S.1 1,nextColumns Q S.1 2)=
      NeutralNineCap.AlternatingOverflowJointStep.jointStep (S.2 1) (S.2 2) d e := by
    simpa only [hd,he] using hjoint
  have htime : 2*(n+1)+2=2*(n+2) := by omega
  have hpair : iterPairs S.2 S.1 2=iterPairs q L (2*(n+2)) := by
    simpa only [htime] using iterPairs_shift L q (2*(n+1)) 2
  have hnextJoint : ((iterPairs q L (2*(n+2))).2 1,
      (iterPairs q L (2*(n+2))).2 2)=
      NeutralNineCap.AlternatingOverflowJointStep.jointStep (S.2 1) (S.2 2) d e := by
    have hp := congrArg (fun z : Nat×(Nat→Nat) => (z.2 1,z.2 2)) hpair
    have hnext : ((iterPairs q L (2*(n+2))).2 1,
        (iterPairs q L (2*(n+2))).2 2)=
        (nextColumns Q S.1 1,nextColumns Q S.1 2) := by
      simpa only [iterPairs,hflatWidth] using hp.symm
    exact hnext.trans hj
  have hnextCycle : ((iterPairs q L (2*(n+2))).2 1,
      (iterPairs q L (2*(n+2))).2 2)=
      NeutralNineCap.AlternatingOverflowJointRank.cycleNext (S.2 1,S.2 2) := by
    have ht : (n+1)+1=n+2 := by omega
    simpa only [evenJoint,ht] using hcycle.2.2.1
  have hcompat := hnextJoint.symm.trans hnextCycle
  exact ⟨hL,hflatWidth,hgrowWidth,hy,hu,hv,hc,hY,hd,he,
    hnextWidth,hnextJoint,hcompat,hfourth⟩

#print axioms infinite_alternation_eventual_joint_fourth_compatibility
end NeutralNineCap.AlternatingOverflowJointFourthCompatibility
