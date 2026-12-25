import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextFronts
import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierExclusion

/-! Remove the neutral16/9 pair using the original phase10 branch witness.
The earlier trace and its B10 source implication remain unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseSevenFiveHeadPairs (u v : Nat) : Prop :=
  (u=11 ∧ (v=9 ∨ v=10 ∨ v=12 ∨ v=14)) ∨
  (u=13 ∧ v=12)

/-- The existing six-pair producer chooses the original B once. Its same
B10 source forces second11, and its same B12 trace rejects the neutral
second16. Both earlier branch interfaces and the old pair predicate remain. -/
theorem returning_phase10_phase7_five_head_pairs
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := PhaseTwelvePrefix.phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned
        (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T) ∧
      PhaseSevenSixHeadPairs ((Q 7).tail.headD 0) ((Q 7).tail.tail.headD 0) ∧
      PhaseSevenFiveHeadPairs ((Q 7).tail.headD 0) ((Q 7).tail.tail.headD 0) ∧
      (Q 7).tail.headD 0≤13 := by
  let V := PhaseTwelvePrefix.phase12Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned
      (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
  obtain ⟨B,htrace,hsource,hpairs⟩ :=
    returning_phase10_phase7_six_head_pairs Q h R z hz hrow10
  have hnot16 : (Q 7).tail.headD 0≠16 := by
    intro h16
    have hbranch := htrace
    rcases hbranch with ⟨_,_,_,_,_,_,_,_,_,hbranch⟩
    rcases hbranch with ⟨hB10,_,_⟩|hB12
    · obtain ⟨A,T,hsub⟩ := hsource hB10
      obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
          hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
          h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
          hs14,hthree⟩ :=
        returning_phase10_two_seven_phase7_three_fronts Q h R A T z hrow10 hsub
      have h11 : (Q 7).tail.headD 0=11 := by
        simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hr11
      omega
    · exact returning_phase10_twelve_one_neutral_rejected
        Q h R z hz hrow10 V B hB12 h16
  have hfive :
      PhaseSevenFiveHeadPairs ((Q 7).tail.headD 0) ((Q 7).tail.tail.headD 0) := by
    rcases hpairs with h11|h13|h16
    · exact Or.inl h11
    · exact Or.inr h13
    · exact False.elim (hnot16 h16.1)
  have hbound : (Q 7).tail.headD 0≤13 := by
    rcases hfive with h11|h13 <;> omega
  exact ⟨B,htrace,hsource,hpairs,hfive,hbound⟩

#print axioms returning_phase10_phase7_five_head_pairs
end UniformCapLeftTailDynamics
