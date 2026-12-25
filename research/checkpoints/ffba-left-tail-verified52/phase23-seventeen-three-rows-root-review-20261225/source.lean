import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenCarryRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeNineExclusion

/-! Preserve the complete same-B17 trace and refine the existing four
actual carry rows using the generic phase33 head9 exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentySevenNineNineSecond PhaseTwentyThreeSeventeenLate
open PhaseTwentyThreeSeventeenCarryRows PhaseThirtyThreeNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyThreeSeventeenThreeRows

abbrev SeventeenThreeCarryRows (k23 k27 v29 c29 a31 c31 a33 : Nat) : Prop :=
  (k23=0 ∧ k27=0 ∧ v29=7 ∧ c29=1 ∧ a31=7 ∧ c31=1 ∧ a33=10) ∨
  (k23=0 ∧ k27=1 ∧ v29=8 ∧ c29=0 ∧ a31=8 ∧ c31=1 ∧ a33=12) ∨
  (k23=1 ∧ k27=1 ∧ v29=5 ∧ c29=1 ∧ a31=3 ∧ c31=0 ∧ a33=10)

/-- This is only a refinement of supplied actual-state rows. The physical
endpoint below supplies every scalar from the same original Q. -/
theorem phase31_state_refines_seventeen_rows
    (k23 k27 v29 c29 a31 c31 a33 : Nat)
    (hrows : SeventeenCarryRows k23 k27 v29 c29 a31)
    (hstate : PhaseThirtyOneHeadState a31 c31 a33)
    (hnine : a33≠9) :
    SeventeenThreeCarryRows k23 k27 v29 c29 a31 c31 a33 ∧
      k23+c31=1 := by
  have hs := hstate
  simp only [PhaseThirtyOneHeadState,List.mem_cons,List.mem_nil_iff,
    or_false,Prod.mk.injEq] at hs
  have hthree : SeventeenThreeCarryRows k23 k27 v29 c29 a31 c31 a33 := by
    rcases hrows with h0|h1|h2|h3
    · have hp : c31=1 ∧ a33=10 := by
        rcases hs with hs|hs|hs|hs|hs|hs <;> omega
      exact Or.inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,
        h0.2.2.2.2,hp.1,hp.2⟩
    · have hp : c31=1 ∧ a33=12 := by
        rcases hs with hs|hs|hs|hs|hs|hs <;> omega
      exact Or.inr (Or.inl ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1,
        h1.2.2.2.2,hp.1,hp.2⟩)
    · have hbad : a33=9 := by
        rcases hs with hs|hs|hs|hs|hs|hs <;> omega
      exact False.elim (hnine hbad)
    · have hp : c31=0 ∧ a33=10 := by
        rcases hs with hs|hs|hs|hs|hs|hs <;> omega
      exact Or.inr (Or.inr ⟨h3.1,h3.2.1,h3.2.2.1,h3.2.2.2.1,
        h3.2.2.2.2,hp.1,hp.2⟩)
  have hsum : k23+c31=1 := by
    rcases hthree with h0|h1|h2 <;> omega
  exact ⟨hthree,hsum⟩

/-- Keep the entire original same-B17 result as a literal prefix, then
append the generic same-Q trace and the three actual carry rows. -/
theorem returning_nine_nine_seventeen_three_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (V B J : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hBword : B=12::9::9::17::J) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      B=12::9::9::17::J ∧ (Q 23).tail.headD 0=3 ∧
      ∃ s R, Q 21=7::14::15::s::R ∧ bounded R ∧ 9≤s ∧
        exitCarry (s::R).reverse 1=1 ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        ((Q 29).tail.headD 0≠4 ∧ (Q 29).tail.headD 0≠9 ∧
          MiddleSupport ((Q 27).tail.headD 0)
            (exitCarry (Q 27).tail.tail.reverse 1) ∧
          LatePorts ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
            ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1)) ∧
        SeventeenLateCells Q ∧
        CorrelatedLateCells Q ∧
        PhaseThirtyOneThirtyEightTrace Q ∧
        (PhaseThirtyThreeHeadState ((Q 33).headD 0)
          (exitCarry (Q 33).tail.reverse 1) ((Q 35).headD 0)
          (exitCarry (Q 35).tail.reverse 1) ∧
          ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1)) ∧
        (Q 31≠[] ∧ PhaseThirtyOneHeadState ((Q 31).headD 0)
          (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0)) ∧
        (Q 33).headD 0≠9 ∧ (Q 31).headD 0≠2 ∧
        SeventeenThreeCarryRows (exitCarry (Q 23).tail.tail.reverse 1)
          (exitCarry (Q 27).tail.tail.reverse 1) ((Q 29).tail.headD 0)
          (exitCarry (Q 29).tail.tail.reverse 1) ((Q 31).headD 0)
          (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
        exitCarry (Q 23).tail.tail.reverse 1+
          exitCarry (Q 31).tail.reverse 0=1 := by
  obtain ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,
      h27,hports,hcells,hcorrelated⟩ :=
    returning_nine_nine_seventeen_carry_rows Q h P hrow12 V B J htrace hlater hBword
  obtain ⟨h31trace,h33heads,h31heads,hnot9,hnot2⟩ :=
    returning_phase33_head_ne_nine Q h
  have hfour : SeventeenCarryRows (exitCarry (Q 23).tail.tail.reverse 1)
      (exitCarry (Q 27).tail.tail.reverse 1) ((Q 29).tail.headD 0)
      (exitCarry (Q 29).tail.tail.reverse 1) ((Q 31).headD 0) := by
    exact hcorrelated.1
  have hrefined := phase31_state_refines_seventeen_rows
    (exitCarry (Q 23).tail.tail.reverse 1) (exitCarry (Q 27).tail.tail.reverse 1)
    ((Q 29).tail.headD 0) (exitCarry (Q 29).tail.tail.reverse 1)
    ((Q 31).headD 0) (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0)
    hfour h31heads.2 hnot9
  exact ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,
    h27,hports,hcells,hcorrelated,h31trace,h33heads,h31heads,
    hnot9,hnot2,hrefined.1,hrefined.2⟩

#print axioms phase31_state_refines_seventeen_rows
#print axioms returning_nine_nine_seventeen_three_rows
end PhaseTwentyThreeSeventeenThreeRows
end UniformCapLeftTailDynamics
