import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenPhaseSeven
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourSevenSixteenFront

/-! The same guarded phase7 necessity rejects B10's phase8 head12 arm.
Every complete earlier witness and port is retained in the physical cut. -/
namespace UniformCapLeftTailDynamics.PhaseSevenTwoSevenJoint
open PhaseTenTwoSevenSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev FourFronts (b x e s d : Nat) : Prop :=
  (b=4 ∧ x=1 ∧ e=0 ∧ s=10 ∧ d=0) ∨
  (b=4 ∧ x=10 ∧ e=1 ∧ s=14 ∧ d=1) ∨
  (b=9 ∧ x=6 ∧ e=0 ∧ s=12 ∧ d=1) ∨
  (b=9 ∧ x=15 ∧ e=1 ∧ s=17 ∧ d=0)

theorem joint_four_fronts
    (b x e s d : Nat)
    (hfront : Phase8TwoSevenFront b x e)
    (hsecond : Phase7SecondSource x s d 1) :
    FourFronts b x e s d := by
  simp only [Phase8TwoSevenFront,Phase7SecondSource,FourFronts] at *
  omega

#print axioms joint_four_fronts
end UniformCapLeftTailDynamics.PhaseSevenTwoSevenJoint

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The head12 arm would force the same next source coefficient9,
while its retained quotient equation requires (9+1)/10=0. -/
theorem returning_phase10_two_seven_phase7_four_fronts
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R A T : List Nat) (z : Nat)
    (hrow10 : Q 10=R++[z,14])
    (htrace : PhaseTenTwoSevenCompleteSourceTrace Q R z A T) :
    PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
      ∃ b D a x E U r s F, bounded D ∧ D≠[] ∧ Q 9=11::b::D ∧
        (b=4 ∨ b=9) ∧ exitCarry D.reverse 1=0 ∧
        exitCarry D ((b+1)/10)=1 ∧
        A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 ∧
        bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧ (a=3 ∨ a=12) ∧
        PhaseTenTwoSevenSource.Phase8TwoSevenFront b x (exitCarry (x::E).reverse 0) ∧
        (x+(a+1)/10)/10=x/10 ∧
        PhaseTenTwoSevenSource.phase8Residual E x=D++[16] ∧
        Q 7=8::U ∧ bounded U ∧ U≠[] ∧ exitCarry U.reverse 0=1 ∧
        exitCarry U 0=0 ∧
        Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
        exitCarry (Q 8) 1=0 ∧ U=r::s::F ∧ bounded F ∧ F≠[] ∧
        ((a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1) ∨
         (a=12 ∧ r=16 ∧ exitCarry (s::F).reverse 0=0)) ∧
        PhaseTenTwoSevenSource.Phase7SecondSource x s (exitCarry F.reverse 0)
          (exitCarry (s::F).reverse 0) ∧
        (s+1)/10=exitCarry (s::F).reverse 0 ∧
        exitCarry F (exitCarry (s::F).reverse 0)=0 ∧
        E=N152CarrySeparation.NeutralRunInverse.aligned F
          (exitCarry (s::F).reverse 0) 0++[8] ∧
        a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1 ∧
        PhaseSevenTwoSevenJoint.FourFronts b x
          (exitCarry (x::E).reverse 0) s (exitCarry F.reverse 0) := by
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage⟩ :=
    returning_phase10_two_seven_phase7_source Q h R A T z hrow10 htrace
  have hfirst3 :
      a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1 := by
    rcases hfirst with hgood|hbad
    · exact hgood
    · obtain ⟨ha12,hr16,hc0⟩ := hbad
      have hs16 : (Q 7).tail.headD 0=16 := by
        simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hr16
      have hreverse0 : exitCarry (Q 7).tail.tail.reverse 0=0 := by
        simpa only [h7word,hUword,List.tail_cons] using hc0
      have hs9 : s=9 := by
        have hh := returning_phase7_sixteen_reverse_zero_second Q h hs16 hreverse0
        simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hh
      have hzero : (s+1)/10=0 := hq.trans hc0
      have hfalse : False := by omega
      exact hfalse.elim
  have hc1 : exitCarry (s::F).reverse 0=1 := hfirst3.2.2
  have hsecond1 : PhaseTenTwoSevenSource.Phase7SecondSource
      x s (exitCarry F.reverse 0) 1 := by
    simpa only [hc1] using hsecond
  have hjoint := PhaseSevenTwoSevenJoint.joint_four_fronts
    b x (exitCarry (x::E).reverse 0) s (exitCarry F.reverse 0) hfront hsecond1
  exact ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
    hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
    h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,
    hfirst3.1,hfirst3.2.1,hc1,hjoint⟩

/-- Direct same-Q projection for subsequent physical exclusions. -/
theorem returning_phase10_two_seven_phase8_head_three
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R A T : List Nat) (z : Nat)
    (hrow10 : Q 10=R++[z,14])
    (htrace : PhaseTenTwoSevenCompleteSourceTrace Q R z A T) :
    (Q 8).headD 0=3 := by
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint⟩ :=
    returning_phase10_two_seven_phase7_four_fronts Q h R A T z hrow10 htrace
  simpa only [h8word,List.headD_cons] using ha3

#print axioms returning_phase10_two_seven_phase7_four_fronts
#print axioms returning_phase10_two_seven_phase8_head_three
end UniformCapLeftTailDynamics
