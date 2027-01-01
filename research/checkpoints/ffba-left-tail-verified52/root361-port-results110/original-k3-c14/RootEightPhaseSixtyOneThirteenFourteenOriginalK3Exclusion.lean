import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase47Prefix

/-! The original phase43-second-three caller retains ThreeLaterTrace on the
SAME Q. Its accepted phase47 second-cell lower bound contradicts the earlier
C14 preimage's literal second cell11. The three original branch hypotheses
remain explicit: no such contradiction is asserted from the relaxed
ThreeSixtySourceTrace or the generic C14 record alone.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing
open PhaseFortyThreeThreeLater
open PhaseSixtyOneThirteenFourteenPhase47Prefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenOriginalK3Exclusion

theorem three_later_phase47_second_lower
    (Q : Nat → List Nat) (h : ThreeLaterTrace Q) :
    14≤(Q 47).tail.headD 0 := by
  obtain ⟨U,W,h45,hU,hThree,hDownstream⟩ := h
  obtain ⟨w,n,v,z,s,P,E,F,Y,R,X,J,
    hW,hw,hP,hPne,hPf,hPr,hn,hnLower,hnUpper,
    hE,hEbound,hEne,hAligned,hV,h47,hRest⟩ := hDownstream
  have hSecond : (Q 47).tail.headD 0=n := by
    have hh := congrArg (fun A : List Nat => A.tail.headD 0) h47
    simpa only [List.tail_cons,List.headD_cons] using hh
  exact hSecond.symm ▸ hnLower

theorem fourteen_phase47_original_k3_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat)
    (h : ThirteenFourteenPhase47PrefixData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) : False := by
  have hReturn := h.earlier.phase49.earlier.returning
  obtain ⟨hHead12,h50,h47,hSix,hThree,hRows,hActual,hLater⟩ :=
    returning_phase43_three_later Q hReturn hsix hp hk3
  have hLower := three_later_phase47_second_lower Q hLater
  have hSecond : (Q 47).tail.headD 0=11 := by
    have hh := congrArg (fun A : List Nat => A.tail.headD 0)
      h.phase47_preimage.source_word
    simpa only [List.tail_cons,List.headD_cons] using hh
  have hImpossible : (14 : Nat)≤11 := by
    simpa only [hSecond] using hLower
  exact (by decide : ¬ (14 : Nat)≤11) hImpossible

#print axioms three_later_phase47_second_lower
#print axioms fourteen_phase47_original_k3_impossible
end PhaseSixtyOneThirteenFourteenOriginalK3Exclusion
end UniformCapLeftTailDynamics
