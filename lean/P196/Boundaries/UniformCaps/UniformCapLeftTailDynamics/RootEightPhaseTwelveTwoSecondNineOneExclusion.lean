import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOneFollowingPort
import Lean.PrivateName

/-! The earlier J1 branch forces outlet1 on the same actual Q39 suffix
whose later complete words force outlet0. Both full traces are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeSecondNineSources PhaseThirtyThreeSecondNineLowSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyNineSecondSources
open PhaseFortyThreeSixSources PhaseThirtyFiveOnePullback
open PhaseThirtyFiveOneFollowingPort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwelveTwoSecondNineOneExclusion

macro "ffba_second9_existing_phase32_head_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineLowSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeSecondNineLowSources.phase32_ten_head_upper))

private theorem joined_one_source_head_ten
    (Q : Nat → List Nat) (hwhole : SecondNineCompleteTrace Q)
    (hone : OneHeadSources
      (Q 33).tail.tail (Q 34).tail.tail (Q 35).tail.tail) :
    (Q 33).tail.tail.headD 0=10 := by
  obtain ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,hcomplete,hjoined⟩ := hwhole
  obtain ⟨v,Y,u,L,K,x,S,M,h29,hY,h30,hL,hLword,h31joined,hearlier,hlen,
    hmap30,h33joined,hK,hKne,hKr,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hx,hSr,hMr,hwdiv,hmap32,hlenS,hlenM⟩ := hjoined
  have hupper := ffba_second9_existing_phase32_head_upper M K hM hMne hKne hmap32
  have hactual : (Q 33).tail.tail.headD 0≤10 := by
    simpa only [h33joined,List.tail_cons] using hupper
  obtain ⟨a,m,A,N,J,hKword,hLword2,hJword,hA,hN,hJ,hNword,hAf,
    hbranches,hmap34,hlenJ,hnext⟩ := hone
  rcases hbranches with ⟨ha10,_,_,_⟩|⟨ha14,_,_,_⟩
  · simpa only [hKword,List.headD_cons] using ha10
  · have hbad : (14:Nat)≤10 := by
      simpa only [hKword,List.headD_cons,ha14] using hactual
    exact False.elim ((by decide : ¬((14:Nat)≤10)) hbad)

private theorem second_nine_forces_five
    (Q : Nat → List Nat) (hc : SourceLateCoupling Q)
    (h9 : (Q 33).tail.headD 0=9) : (Q 35).tail.headD 0=5 := by
  rcases hc with ⟨_,h5,_,_,_⟩|⟨hother,_,_,_,_⟩
  · exact h5
  · rcases hother with h10|h14
    · exact False.elim ((by decide : (9:Nat)≠10) (h9.symm.trans h10))
    · exact False.elim ((by decide : (9:Nat)≠14) (h9.symm.trans h14))

private theorem allowed_second_bounds (p : Nat)
    (hp : p=0 ∨ p=1 ∨ p=2 ∨ p=5 ∨ p=6) :
    p≤6 ∧ p≠3 := by
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide

abbrev SecondNineTwoSidedTrace (Q : Nat → List Nat) : Prop :=
  SecondNineCompleteTrace Q ∧ SecondNineLowConsequences Q ∧
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
    ((Q 39).tail.headD 0=0 ∨ (Q 39).tail.headD 0=1 ∨
      (Q 39).tail.headD 0=2 ∨ (Q 39).tail.headD 0=5 ∨
      (Q 39).tail.headD 0=6) ∧
    ((Q 39).tail.headD 0=2 → exitCarry (Q 39).tail.tail.reverse 1=0)

/-- No phase31-head hypothesis is needed. The original phase12 terminal2
premise remains explicit, 和 both complete source traces are returned. -/
theorem returning_phase12_two_second9_third_not_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineTwoSidedTrace Q ∧ (Q 35).tail.tail.headD 0≠1 := by
  have hprior := returning_phase12_two_second9_consequences Q h P hrow12 h9
  have hdown := returning_phase37_six_phase39_second_sources Q h hprior.2.2.2.1
  refine ⟨⟨hprior.1,hprior.2,hdown⟩,?_⟩
  intro h1
  have hbase := hdown.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc⟩ := hbase
  have h5 := second_nine_forces_five Q hc h9
  have hone := (returning_phase35_five_third_one_sources Q h).2 h5 h1
  have hK10 := joined_one_source_head_ten Q hprior.1 hone
  have hb := allowed_second_bounds ((Q 39).tail.headD 0) hdown.2.2.1
  have honecarry := returning_phase35_one_second_two_following_one
    Q h h5 h1 hK10 hb.1 hb.2
  have hzero := hdown.2.2.2 honecarry.1
  exact (by decide : (0:Nat)≠1) (hzero.symm.trans honecarry.2)

private theorem small_not_one (j : Nat) (hj : j≤2) (hne : j≠1) :
    j=0 ∨ j=2 := by omega

/-- The actual phase35 third cell has only the zero 和 two arms left. -/
theorem returning_phase12_two_second9_zero_or_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineTwoSidedTrace Q ∧
      ((Q 35).tail.tail.headD 0=0 ∨ (Q 35).tail.tail.headD 0=2) := by
  have hp := returning_phase12_two_second9_third_not_one Q h P hrow12 h9
  exact ⟨hp.1,small_not_one ((Q 35).tail.tail.headD 0) hp.1.2.1.1 hp.2⟩

#print axioms returning_phase12_two_second9_third_not_one
#print axioms returning_phase12_two_second9_zero_or_two
end PhaseTwelveTwoSecondNineOneExclusion
end UniformCapLeftTailDynamics
