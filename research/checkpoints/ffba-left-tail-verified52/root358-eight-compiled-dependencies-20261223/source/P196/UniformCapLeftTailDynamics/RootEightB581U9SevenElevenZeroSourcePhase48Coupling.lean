import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenZeroLower
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The canonical phase47 residual with reverse inlet1/value0 forces
the phase48 aligned residual to have reverse inlet0/value1.
The accepted phase48 split and all complete original words are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenZeroLower
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace B581U9SevenElevenZeroSourcePhase48Coupling

abbrev ElevenZeroSourcePhase48Data (Q : Nat → List Nat) : Prop :=
  let X := (Q 47).drop 3
  let Y := (Q 48).drop 3
  let T := (Q 49).drop 3
  Q 47=16::11::8::X ∧ Q 48=14::3::17::Y ∧ Q 49=7::8::11::T ∧
    bounded X ∧ bounded Y ∧ bounded T ∧
    X≠[] ∧ Y≠[] ∧ T≠[] ∧ Y=aligned X 0 1 ∧
    exitCarry X 0=1 ∧ exitCarry X.reverse 1=0 ∧
    exitCarry Y.reverse 0=1 ∧ exitCarry T 1=0 ∧
    Y.length=X.length ∧ T.length=X.length ∧
    Terminal16State (X++[13]) 6 ∧
    Terminal16State (T++[4,10]) 8 ∧
    paddedScan Y 1 0 8 2=T++[4]

/-- The accepted phase48 record is consumed on its identical physical
suffix. No new finite prefix classification or reverse-inlet substitution
is used. The literal source13 and target4/10 boundaries remain explicit. -/
theorem seven_eight_eleven_zero_source_positive_image
    (Q : Nat → List Nat)
    (hEven : SevenEvenOpeningTrace Q)
    (hEight : SevenEightOpeningFacts Q)
    (hPhase48 : SevenEightElevenPhase48Trace Q)
    (h11 : (Q 49).tail.tail.headD 0=11)
    (hZero : exitCarry ((Q 47).drop 3).reverse 1=0) :
    SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q ∧
      SevenEightElevenPhase48Trace Q ∧
      (Q 49).tail.tail.headD 0=11 ∧ ElevenZeroSourcePhase48Data Q := by
  have hEvenKeep := hEven
  have hEightKeep := hEight
  have hPhase48Keep := hPhase48
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,
    h45,h46,h47,h48,h49,hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAP,hKP,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hw : w=5 := by
    simpa only [h45,List.tail_cons,List.headD_cons] using hw5
  have hn : n=11 := by
    simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by
    simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hh8 : h=8 := by
    unfold SevenEvenOpeningRows at hrows
    rcases hrows with ⟨hh,hcases⟩
    rcases hcases with hFive | hSeven
    · omega
    · omega
  obtain ⟨j,X,hKshape⟩ := List.exists_cons_of_ne_nil hKne
  have hQ47 : Q 47=16::11::j::X := by
    simpa only [hn,hKshape] using h47
  have hXcut : (Q 47).drop 3=X := by
    rw [hQ47]
    rfl
  have hX : bounded X := by
    intro a ha
    apply hK a
    rw [hKshape]
    exact List.mem_cons_of_mem j ha
  have hXr : exitCarry X.reverse 1=0 := by
    simpa only [hXcut] using hZero
  have hKr : exitCarry K.reverse 1=0 := by
    simpa only [h47,List.tail_cons] using hKr0
  have hjquot : j/10=0 := by
    simpa only [hKshape,List.reverse_cons,exit_append,exitCarry,hXr,Nat.add_zero]
      using hKr
  have hj9 : j≤9 := by omega
  obtain ⟨d,Y,hQ48old,hY,hYne,hYLen,hd,hTail48⟩ := hPhase48
  have hDshape : D=d::Y := by
    have hh : 14::3::D=14::3::d::Y := by
      simpa only [hy] using h48.symm.trans hQ48old
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hDactual : d::Y=aligned (j::X) 1 1 := by
    have hh : D=aligned (j::X) 1 1 := by
      simpa only [hKshape] using hDword
    exact hDshape.symm.trans hh
  have hAlignedParts := List.cons.inj (hDactual.trans (aligned_cons j X 1 1))
  have hjmod : j%10=j := Nat.mod_eq_of_lt (by omega)
  have hdhead : d=(j+1)%10+j := by
    simpa only [hXr,Nat.add_zero,hjmod] using hAlignedParts.1
  have hj8 : j=8 := by
    by_cases hNine : j=9
    · have hd9 : d=9 := by
        simpa only [hNine,Nat.reduceAdd,Nat.reduceMod] using hdhead
      rcases hd with hEight | hSeventeen <;> omega
    · have hjlt : j+1<10 := by omega
      have hjnext : (j+1)%10=j+1 := Nat.mod_eq_of_lt hjlt
      rw [hjnext] at hdhead
      rcases hd with hEight | hSeventeen <;> omega
  have hd17 : d=17 := by
    simpa only [hj8,Nat.reduceAdd,Nat.reduceMod] using hdhead
  have hYword : Y=aligned X 0 1 := by
    simpa only [hj8,Nat.reduceAdd,Nat.reduceDiv] using hAlignedParts.2
  have hQ47fixed : Q 47=16::11::8::X := by
    simpa only [hj8] using hQ47
  have hQ48 : Q 48=14::3::17::Y := by
    simpa only [hd17] using hQ48old
  have hYcut : (Q 48).drop 3=Y := by
    rw [hQ48]
    rfl
  have hXf : exitCarry X 0=1 := by
    simpa only [hKshape,hj8,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hXne : X≠[] := by
    intro hz
    have hbad : (0:Nat)=1 := by
      simpa only [hz,exitCarry] using hXf
    omega
  obtain ⟨z,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hz11 : z=11 := by
    simpa only [h49,hRshape,List.tail_cons,List.headD_cons] using h11
  have hRword : R=11::T := by
    simpa only [hz11] using hRshape
  have hQ49 : Q 49=7::8::11::T := by
    simpa only [hh8,hRword] using h49
  have hTcut : (Q 49).drop 3=T := by
    rw [hQ49]
    rfl
  have hT : bounded T := by
    intro a ha
    apply hR a
    rw [hRword]
    exact List.mem_cons_of_mem 11 ha
  have hTf : exitCarry T 1=0 := by
    simpa only [hRword,exitCarry,Nat.add_zero,Nat.reduceDiv] using hRf
  have hTne : T≠[] := by
    intro hz
    have hbad : (1:Nat)=0 := by
      simpa only [hz,exitCarry] using hTf
    omega
  have hYX : Y.length=X.length :=
    (congrArg List.length hYword).trans
      (PhaseFourteenThirtySmallOnePrefixInverse.aligned_length X 0 1)
  have hYT : Y.length=T.length := by
    simpa only [hQ49,List.tail_cons] using hYLen
  have hTX : T.length=X.length := hYT.symm.trans hYX
  have hN : bounded (11::A) := by
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · decide
    · exact hA a ha
  have hMap46actual :
      11::K=paddedScan (11::A) 1 1
        (8+exitCarry (11::A).reverse 1) 4 := by
    simpa only [hn,sevenPhase46Residual,paddedScan,Nat.reduceMul,
      Nat.reduceAdd,Nat.add_zero] using hMap46
  have hStateAll0 := padded_terminal16_state (11::A) (11::K) 1 1
    (8+exitCarry (11::A).reverse 1) 4 9 hN (by decide) (by decide) (by decide)
    (by omega) hMap46actual
  have hStateAll : Terminal16State (11::(K++[13])) 9 := by
    simpa only [List.cons_append,Nat.reduceAdd] using hStateAll0
  have hKState : Terminal16State (K++[13]) 2 :=
    terminal16_normal_step (K++[13]) 9 11 hStateAll (by decide) (by decide)
  have hEightState : Terminal16State (8::(X++[13])) 2 := by
    simpa only [hKshape,hj8,List.cons_append] using hKState
  have hXState : Terminal16State (X++[13]) 6 :=
    terminal16_normal_step (X++[13]) 2 8 hEightState (by decide) (by decide)
  obtain ⟨x,F,hXshape⟩ := List.exists_cons_of_ne_nil hXne
  have hxLower : 6≤x+1 := by
    have hh := (terminal16_head_bounds (X++[13]) 6 hXState).1
    simpa only [hXshape,List.cons_append,List.headD_cons] using hh
  have hxReverse : (x+exitCarry F.reverse 1)/10=0 := by
    simpa only [hXshape,List.reverse_cons,exit_append,exitCarry] using hXr
  have hxlt : x<10 := by omega
  have hxsumlt : x+exitCarry F.reverse 1<10 := by omega
  have hxmod : x%10=x := Nat.mod_eq_of_lt hxlt
  have hxsum : (x+exitCarry F.reverse 1)%10=x+exitCarry F.reverse 1 :=
    Nat.mod_eq_of_lt hxsumlt
  have hxdiv : x/10=0 := by omega
  have hYfull :
      Y=(x+(x+exitCarry F.reverse 1))::aligned F 0 1 := by
    have hh : Y=aligned (x::F) 0 1 := by
      simpa only [hXshape] using hYword
    simpa only [Nat.add_zero,hxmod,hxsum,hxdiv] using
      hh.trans (aligned_cons x F 0 1)
  have hYquot :
      exitCarry Y.reverse 0=
        (x+(x+exitCarry F.reverse 1)+exitCarry (aligned F 0 1).reverse 0)/10 := by
    simp only [hYfull,List.reverse_cons,exit_append,exitCarry]
  have hYbound : exitCarry Y.reverse 0≤1 :=
    exit_bound Y.reverse 0 (by decide)
      (fun a ha => hY a (List.mem_reverse.mp ha))
  have hYreverse : exitCarry Y.reverse 0=1 := by omega
  have hTailMap : paddedScan Y 1 0 8 2=T++[4] := by
    simpa only [eightElevenPhase48Tail,paddedScan,hd17,hQ49,List.tail_cons,
      hYreverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail48
  have hTargetState0 := padded_terminal16_state Y (T++[4]) 1 0 8 2 8
    hY (by decide) (by decide) (by decide) (by omega) hTailMap.symm
  have hTargetState : Terminal16State (T++[4,10]) 8 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,Nat.reduceAdd]
      using hTargetState0
  refine ⟨hEvenKeep,hEightKeep,hPhase48Keep,h11,?_⟩
  dsimp only [ElevenZeroSourcePhase48Data]
  rw [hXcut,hYcut,hTcut]
  exact ⟨hQ47fixed,hQ48,hQ49,hX,hY,hT,hXne,hYne,hTne,hYword,
    hXf,hXr,hYreverse,hTf,hYX,hTX,hXState,hTargetState,hTailMap⟩

end B581U9SevenElevenZeroSourcePhase48Coupling
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581U9SevenElevenZeroSourcePhase48Coupling.seven_eight_eleven_zero_source_positive_image
