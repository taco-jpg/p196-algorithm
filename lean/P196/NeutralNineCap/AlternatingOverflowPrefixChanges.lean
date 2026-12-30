import P196.NeutralNineCap.AlternatingOverflowJointFourthCompatibility

/-! A necessary repeated prefix-complexity event in the SAME original
alternating history. No stable band, cap bound, return, or actual196
occurrence is assumed. -/
namespace NeutralNineCap.AlternatingOverflowPrefixChanges
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowEventualJointCycle
open NeutralNineCap.AlternatingOverflowJointRank
open NeutralNineCap.AlternatingOverflowJointStep
open NeutralNineCap.AlternatingOverflowFourthCoefficient
open NeutralNineCap.AlternatingOverflowJointFourthCompatibility

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def ThreePrefixChanges (q : Nat→Nat) : Prop :=
  q 0≠q 1 ∧ q 1≠q 2 ∧ q 2≠q 3

private theorem repeat_nine_forces_zero :
    ∀ u v : Fin 2,
      jointStep 12 9 ((9+u.val)/10)
        ((2*9+(9+1)/10+u.val-
          10*((9+(9+1)/10)/10+(9+u.val)/10)+v.val)/10)=(13,5) →
      fourthStep 12 9 9 u.val v.val=0 := by
  decide

/-- At phase(12,9), the current or immediately next original even row
has three successive differences in its first four coefficients. -/
theorem phase_twelve_current_or_next_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) (hphase : evenJoint q L n=(12,9)) :
    ThreePrefixChanges (iterPairs q L (2*(n+1))).2 ∨
      ThreePrefixChanges (iterPairs q L (2*((n+1)+1))).2 := by
  let S:=iterPairs q L (2*(n+1))
  let R:=iterPairs q L (2*(n+2))
  let Q:=nextColumns S.2 S.1
  let u:=carry S.2 (S.1-4)
  let v:=carry Q (S.1-4)
  have hnow:=infinite_alternation_eventual_first_three_cycle L q hAd hclock n hn
  have hthen:=infinite_alternation_eventual_first_three_cycle L q hAd hclock
    (n+1) (by omega)
  have h0 : S.2 0=8 := hnow.1
  change (S.2 1,S.2 2)=(12,9) at hphase
  have h1 : S.2 1=12 := congrArg Prod.fst hphase
  have h2 : S.2 2=9 := congrArg Prod.snd hphase
  by_cases h3 : S.2 3=9
  · have hports:=infinite_alternation_eventual_joint_fourth_compatibility
      L q hAd hclock n hn
    rcases hports with ⟨hw,hfw,hgw,hy,hu,hv,hcycle,hY,hd,he,hW,hJ,hC,hF⟩
    have hu' : u<2 := by change u≤1 at hu;omega
    have hv' : v<2 := by change v≤1 at hv;omega
    have hc :
        jointStep 12 9 ((9+u)/10)
          ((2*9+(9+1)/10+u-
            10*((9+(9+1)/10)/10+(9+u)/10)+v)/10)=(13,5) := by
      change jointStep (S.2 1) (S.2 2) ((S.2 3+u)/10)
        ((2*S.2 3+(S.2 2+1)/10+u-
          10*((S.2 3+(S.2 2+1)/10)/10+(S.2 3+u)/10)+v)/10)=
        cycleNext (S.2 1,S.2 2) at hC
      rw [h1,h2,h3] at hC
      exact hC
    have hz:=repeat_nine_forces_zero ⟨u,hu'⟩ ⟨v,hv'⟩ hc
    have hr3 : R.2 3=0 := by
      change R.2 3=fourthStep (S.2 1) (S.2 2) (S.2 3) u v at hF
      rw [h1,h2,h3] at hF
      exact hF.trans hz
    have hr0 : R.2 0=8 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using hthen.1
    have hrpair : (R.2 1,R.2 2)=(13,5) := by
      have hh:=hnow.2.2.1
      change (R.2 1,R.2 2)=cycleNext (S.2 1,S.2 2) at hh
      rw [h1,h2] at hh
      exact hh
    have hr1 : R.2 1=13 := congrArg Prod.fst hrpair
    have hr2 : R.2 2=5 := congrArg Prod.snd hrpair
    right
    change ThreePrefixChanges R.2
    unfold ThreePrefixChanges
    omega
  · left
    change ThreePrefixChanges S.2
    unfold ThreePrefixChanges
    omega

private theorem phase_twelve_within_three
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) :
    ∃ j, j≤3 ∧ evenJoint q L (n+j)=(12,9) := by
  have hn0:=infinite_alternation_eventual_first_three_cycle L q hAd hclock n hn
  have hn1:=infinite_alternation_eventual_first_three_cycle L q hAd hclock
    (n+1) (by omega)
  have hn2:=infinite_alternation_eventual_first_three_cycle L q hAd hclock
    (n+2) (by omega)
  have e0 : evenJoint q L (n+1)=cycleNext (evenJoint q L n) := hn0.2.2.1
  have e1 : evenJoint q L (n+2)=cycleNext (evenJoint q L (n+1)) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using hn1.2.2.1
  have e2 : evenJoint q L (n+3)=cycleNext (evenJoint q L (n+2)) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using hn2.2.2.1
  have hc:=hn0.2.1
  simp only [cycle,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with ((⟨ha,hx⟩ | ⟨ha,hx⟩) | ⟨ha,hx⟩) | ⟨ha,hx⟩
  · refine ⟨0,by omega,?_⟩
    exact (show evenJoint q L n=(12,9) from Prod.ext ha hx)
  · refine ⟨3,by omega,?_⟩
    have hs : evenJoint q L n=(13,5) := Prod.ext ha hx
    rw [e2,e1,e0,hs]
    rfl
  · refine ⟨2,by omega,?_⟩
    have hs : evenJoint q L n=(14,8) := Prod.ext ha hx
    rw [e1,e0,hs]
    rfl
  · refine ⟨1,by omega,?_⟩
    have hs : evenJoint q L n=(16,16) := Prod.ext ha hx
    rw [e0,hs]
    rfl

/-- Every five successive even rows from original time16 onward include
a first-four prefix with three consecutive changes. This is an all-time
necessary event, not an existence assertion for an alternating orbit. -/
theorem infinite_alternation_repeated_three_prefix_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) :
    ∃ j, j≤4 ∧
      ThreePrefixChanges (iterPairs q L (2*((n+j)+1))).2 := by
  obtain ⟨j,hj,hphase⟩:=phase_twelve_within_three L q hAd hclock n hn
  have h:=phase_twelve_current_or_next_changes L q hAd hclock (n+j)
    (by omega) hphase
  rcases h with h|h
  · exact ⟨j,by omega,h⟩
  · refine ⟨j+1,by omega,?_⟩
    simpa only [Nat.add_assoc] using h

#print axioms phase_twelve_current_or_next_changes
#print axioms infinite_alternation_repeated_three_prefix_changes
end NeutralNineCap.AlternatingOverflowPrefixChanges
