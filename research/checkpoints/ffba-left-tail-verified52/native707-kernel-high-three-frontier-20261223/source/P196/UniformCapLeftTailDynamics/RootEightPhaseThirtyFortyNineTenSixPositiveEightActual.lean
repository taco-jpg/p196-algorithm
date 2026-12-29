import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFortyNineTenSixPositiveEightNineActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion

/-! The existing accepted second-nine exclusion removes the positive bit
on the same actual Q49. Both complete parent returns remain first.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenNineSixty
open PhaseFortyNineSevenNineExclusion
open PhaseThirtyThirtyNineTenSixPositiveLateActual
open PhaseThirtyFortyNineTenSixPositiveEightNineActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyFortyNineTenSixPositiveEightActual

abbrev PositiveEightNineTrace (Q : Nat → List Nat) (R : List Nat) : Prop :=
    PositiveLateTrace Q R ∧ SevenContinuationTrace Q ∧
    ∃ k A N a M V t Y1 H1,
      k≤1 ∧ bounded A ∧ Q 45=8::9::5::(12+k)::A ∧
      N=aligned (5::(12+k)::A) 0 1 ∧ bounded N ∧
      a=exitCarry A.reverse 1 ∧ a≤1 ∧ M=aligned A 1 1 ∧ bounded M ∧
      N=11::(4+2*k+a)::M ∧ exitCarry N.reverse 1=1 ∧
      Q 46=(18::N)++[14] ∧
      V=paddedScan M 0 1 (4+2*k+a+exitCarry M.reverse 1) 4 ∧ bounded V ∧
      Q 47=16::11::(6+2*k+a)::V ∧
      11::(6+2*k+a)::V=sevenPhase46Residual N 1 0 ∧
      t=exitCarry ((6+2*k+a)::V).reverse 1 ∧ t≤1 ∧
      Y1=aligned ((6+2*k+a)::V) 1 1 ∧ bounded Y1 ∧
      Q 48=14::(3+t)::Y1 ∧ exitCarry ((3+t)::Y1).reverse 0=0 ∧
      Q 49=7::(8+t)::H1 ∧ bounded H1 ∧
      exitCarry ((8+t)::H1).reverse 0=0 ∧
      H1++[4]=paddedScan Y1 0 0 (3+t+exitCarry Y1.reverse 0) 2 ∧
      (t=1 → k=1 ∧ a=1 ∧ exitCarry V.reverse 1=1)

abbrev AcceptedSevenNineExclusionTrace (Q : Nat → List Nat) : Prop :=
    (((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      PhaseFortyThreeSevenSevenEarlier.SevenSevenEarlierTrace Q) ∧
      PhaseFortyThreeSevenSevenSameJ.SevenSevenSameJTrace Q) ∧
      NineSixtyContinuation Q) ∧
    (Q 49).tail.headD 0≠9 ∧ (Q 45).tail.tail.headD 0≠8 ∧
    ((Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=7)

private theorem eight_bit_not_nine (t : Nat) (ht : t≤1) (hn : 8+t≠9) : t=0 := by
  omega

theorem returning_ten_six_positive_eight_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    PositiveEightNineTrace Q R ∧ AcceptedSevenNineExclusionTrace Q ∧
    ∃ k A a M V Y1 H1,
      k≤1 ∧ bounded A ∧ a=exitCarry A.reverse 1 ∧ a≤1 ∧
      Q 45=8::9::5::(12+k)::A ∧ M=aligned A 1 1 ∧ bounded M ∧
      V=paddedScan M 0 1 (4+2*k+a+exitCarry M.reverse 1) 4 ∧ bounded V ∧
      Q 47=16::11::(6+2*k+a)::V ∧
      exitCarry ((6+2*k+a)::V).reverse 1=0 ∧
      Y1=aligned ((6+2*k+a)::V) 1 1 ∧ bounded Y1 ∧
      Q 48=14::3::Y1 ∧ exitCarry (3::Y1).reverse 0=0 ∧
      Q 49=7::8::H1 ∧ bounded H1 ∧ exitCarry (8::H1).reverse 0=0 ∧
      H1++[4]=paddedScan Y1 0 0 (3+exitCarry Y1.reverse 0) 2 := by
  have hParent : PositiveEightNineTrace Q R :=
    returning_ten_six_positive_eight_nine_words Q h R h29
  have hSaved := hParent
  have hEarly := hSaved.1.1.2
  rcases hEarly with
    ⟨uBase,BBase,MBase,CBase,cBase,DBase,PBase,hBBase,huBase0,huBase1,
      h35Base,hMBaseDef,hMBase,hCBase,hCBaseNe,hCBaseNine,h37,
      hCBaseMap,hcBaseDef,hcBase,hDBaseDef,hDBase,hPBaseDef,hPBase,h38Base,
      h39Base,hSBase,h40Base⟩
  have hLate := hSaved.1.2.2
  rcases hLate with
    ⟨c,P,J,b0,M0,F,F1,G,K,k0,L,A0,hc,hP,h39,hJdef,hJ,hb0def,hb0,
      hM0def,hM0,hJshape,hJr,h40,h41,hF,hFmap,hFshape,hF1,hF1map,hFr,
      hGdef,hG,h42,hK,h43,hKmap,hk0def,hk0,hLdef,hL,h44,hA0,h45old,hA0map⟩
  have hsix : (Q 37).tail.headD 0=6 := by
    simp only [h37,List.tail_cons,List.headD_cons]
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 :=
    Or.inr (by simp only [h39,List.tail_cons,List.headD_cons])
  have hk7 : (Q 43).tail.headD 0=7 := by
    simp only [h43,List.tail_cons,List.headD_cons]
  have hExclusion : AcceptedSevenNineExclusionTrace Q :=
    returning_phase43_seven_seven_nine_exclusion Q h hsix hp hk7
  rcases hParent.2.2 with
    ⟨k,A,N,a,M,V,t,Y1,H1,hk,hA,h45,hNword,hN,hadef,ha,hMdef,hM,
      hNshape,hNr,h46,hVdef,hV,h47,hZmap,htdef,ht,hY1def,hY1,
      h48,hYr,h49,hH1,hHr,hH1map,hOne⟩
  have hnot9 : 8+t≠9 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using hExclusion.2.1
  have htZero : t=0 := eight_bit_not_nine t ht hnot9
  have hReverse : exitCarry ((6+2*k+a)::V).reverse 1=0 :=
    htdef.symm.trans htZero
  have h48new : Q 48=14::3::Y1 := by
    simpa only [htZero,Nat.add_zero] using h48
  have hYrNew : exitCarry (3::Y1).reverse 0=0 := by
    simpa only [htZero,Nat.add_zero] using hYr
  have h49new : Q 49=7::8::H1 := by
    simpa only [htZero,Nat.add_zero] using h49
  have hHrNew : exitCarry (8::H1).reverse 0=0 := by
    simpa only [htZero,Nat.add_zero] using hHr
  have hHmapNew : H1++[4]=paddedScan Y1 0 0 (3+exitCarry Y1.reverse 0) 2 := by
    simpa only [htZero,Nat.add_zero] using hH1map
  exact ⟨hSaved,hExclusion,k,A,a,M,V,Y1,H1,hk,hA,hadef,ha,h45,hMdef,hM,
    hVdef,hV,h47,hReverse,hY1def,hY1,h48new,hYrNew,h49new,hH1,hHrNew,hHmapNew⟩

#print axioms eight_bit_not_nine
#print axioms returning_ten_six_positive_eight_words
end PhaseThirtyFortyNineTenSixPositiveEightActual
end UniformCapLeftTailDynamics
