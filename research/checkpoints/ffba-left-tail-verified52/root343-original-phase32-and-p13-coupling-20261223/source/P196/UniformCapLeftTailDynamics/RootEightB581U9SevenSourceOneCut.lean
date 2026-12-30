import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9EightFifteenHeadCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFiveExclusion

/-! Refine the original pair8,15 D-head7 branch to the SAME source7,1.
Both existing first-head suppliers and the source5 exclusion are reused.
The inherited eaa3 deficit dependency remains pending.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseTwoU9EightFifteenHeadCut
open B581U9SevenCompleteCut B581U9SevenFiveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenSourceOneCut

theorem phase2_u9_eight_fifteen_seven_source_one_cut
    (H D Z F E : List Nat)
    (hHState : Terminal16State (H++[10]) 7)
    (hHMap : AlignedPaddedState H (D++[16]) 1 0 0 1 8 0)
    (hHExact : paddedScan (aligned H 1 0) 1 0
      (exitCarry (aligned H 1 0).reverse 0) 8=D++[16])
    (hDHead : D.headD 0=7)
    (hDState : Terminal16State D 1)
    (hZState : Terminal16State (Z++[10,13]) 9)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZExact : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hEState : Terminal16State (E++[16,16]) 2) :
    ∃ P A V K, H=7::1::P ∧ D=7::8::A ∧ Z=14::13::V ∧ F=10::9::K ∧
      bounded P ∧ exitCarry P.reverse 0=0 ∧ Terminal16State (P++[10]) 1 ∧
      AlignedPaddedState P (A++[16]) 0 0 0 2 8 0 ∧
      paddedScan (aligned P 0 0) 0 0
        (2+exitCarry (aligned P 0 0).reverse 0) 8=A++[16] ∧
      AlignedPaddedState A (V++[10]) 0 1 1 8 4 1 ∧
      paddedScan (aligned A 0 1) 1 1
        (7+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] ∧
      AlignedPaddedState V K 1 1 0 8 2 1 ∧
      paddedScan (aligned V 1 1) 0 0
        (8+exitCarry (aligned V 1 1).reverse 0) 2=K ∧
      bounded K ∧ exitCarry K.reverse 0=1 := by
  obtain ⟨A,V,K,hDWord,hZWord,hFWord,hK,hKReverse,
      hAFrame,hAExact,hVFrame,hVExact⟩ :=
    phase4_phase6_phase8_u9_seven_complete_cut D Z F E
      hDHead hDState hZState hDMap hDExact hZMap hZExact hFMap hEState
  obtain ⟨x,P0,d,A0,z,V0,f,K0,s,rD,rZ,rF,
      hHWord,hD0Word,hZ0Word,hF0Word,hK0Ne,hCases,hs,
      hP0,hP0Image,hP0Reverse,hP0State,hP0Exact,hThree,
      hA0Frame,hV0Frame,hK0Frame⟩ :=
    phase2_u9_eight_fifteen_complete_head_cut H D Z F E
      hHState hHMap hHExact hDMap hZMap hFMap hEState
  have hd : d=7 := by simpa only [hD0Word,List.headD_cons] using hDHead
  have hFirst : x=7 ∧ s=0 := by
    unfold U9EightFifteenPhaseTwoHeadCase at hCases
    omega
  obtain ⟨hxSeven,hsZero⟩ := hFirst
  have hHSeven : H=7::P0 := by simpa only [hxSeven] using hHWord
  have hA0Word : A0=8::A := (List.cons.inj (hD0Word.symm.trans hDWord)).2
  have hP0Zero : exitCarry P0.reverse 0=0 := hP0Reverse.trans hsZero
  have hP0BoundImage : bounded (aligned P0 0 0) := by
    simpa only [hxSeven,Nat.reduceAdd,Nat.reduceDiv] using hP0Image
  have hP0StateZero : Terminal16State (P0++[10]) 0 := by
    simpa only [hxSeven,if_neg (by decide : (7 : Nat)≠6),Nat.reduceSub]
      using hP0State
  have hP0ImageBit : exitCarry (aligned P0 0 0).reverse 0≤1 :=
    exit_bound (aligned P0 0 0).reverse 0 (by decide)
      (fun a ha => hP0BoundImage a (List.mem_reverse.mp ha))
  have hP0Pad : (15+exitCarry (aligned P0 0 0).reverse 0)%10=
      5+exitCarry (aligned P0 0 0).reverse 0 := by omega
  have hP0Scan : paddedScan (aligned P0 0 0) 1 0
      (5+exitCarry (aligned P0 0 0).reverse 0) 8=8::(A++[16]) := by
    simpa only [hxSeven,hsZero,hA0Word,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,hP0Pad,List.cons_append] using hP0Exact
  have hP0Ne : P0≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hP0Scan
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,List.length_nil,List.length_cons,List.length_append] at hh
    omega
  obtain ⟨p,P,hP0Word⟩ : ∃ p P, P0=p::P := by
    cases P0 with
    | nil => exact False.elim (hP0Ne rfl)
    | cons p P => exact ⟨p,P,rfl⟩
  have hP : bounded P := fun a ha => hP0 a
    (by rw [hP0Word]; exact List.mem_cons_of_mem p ha)
  let t := exitCarry P.reverse 0
  have ht : t≤1 := exit_bound P.reverse 0 (by decide)
    (fun a ha => hP a (List.mem_reverse.mp ha))
  have hSource : (p+t)/10=0 := by
    simpa only [hP0Word,List.reverse_cons,exit_append,exitCarry,t]
      using hP0Zero
  let g := p%10+(p+t)%10
  let G := aligned P (p/10) 0
  have hForm : aligned P0 0 0=g::G := by
    simp only [hP0Word,aligned_cons,g,G,t,Nat.add_zero]
  have hG : bounded G := fun a ha => hP0BoundImage a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hImage : exitCarry (aligned P0 0 0).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+1)%10+(5+(g+u)/10)=8 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hP0Scan
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [List.headD_cons] using hh
  have hCasesP : (p=1 ∧ t=0) ∨ (p=5 ∧ t=1) := by
    dsimp only [g] at hHead
    omega
  rcases hCasesP with ⟨hpOne,htZero⟩ | ⟨hpFive,htOne⟩
  · have hPReverse : exitCarry P.reverse 0=0 := htZero
    have hg : g=2 := by
      dsimp only [g]
      rw [hpOne,htZero]
      rfl
    have hPImage : bounded (aligned P 0 0) := by
      simpa only [G,hpOne,Nat.reduceDiv] using hG
    have hFormOne : aligned P0 0 0=2::aligned P 0 0 := by
      simpa only [hg,G,hpOne,Nat.reduceDiv] using hForm
    have hPImageBit : exitCarry (aligned P 0 0).reverse 0≤1 :=
      exit_bound (aligned P 0 0).reverse 0 (by decide)
        (fun a ha => hPImage a (List.mem_reverse.mp ha))
    have hTailPad : (2+exitCarry (aligned P 0 0).reverse 0)%10=
        2+exitCarry (aligned P 0 0).reverse 0 := by omega
    have hPExact : paddedScan (aligned P 0 0) 0 0
        (2+exitCarry (aligned P 0 0).reverse 0) 8=A++[16] := by
      have hh := congrArg List.tail hP0Scan
      simpa only [hFormOne,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,hTailPad] using hh
    have hPState : Terminal16State (P++[10]) 1 :=
      terminal16_normal_step (P++[10]) 0 1
        (by simpa only [hP0Word,hpOne,List.cons_append] using hP0StateZero)
        (by decide) (by decide)
    have hPFrame : AlignedPaddedState P (A++[16]) 0 0 0 2 8 0 :=
      { source_bounded := hP
        image_bounded := hPImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hPReverse
        source_reverse_bit := by decide
        scan := ⟨0,2+exitCarry (aligned P 0 0).reverse 0,by decide,
          by omega,hPExact⟩ }
    have hHOne : H=7::1::P := by
      simpa only [hP0Word,hpOne] using hHSeven
    exact ⟨P,A,V,K,hHOne,hDWord,hZWord,hFWord,hP,hPReverse,hPState,
      hPFrame,hPExact,hAFrame,hAExact,hVFrame,hVExact,hK,hKReverse⟩
  · have hHFive : H=7::5::P := by
      simpa only [hP0Word,hpFive] using hHSeven
    exact False.elim
      (phase2_u9_eight_fifteen_seven_five_impossible H D Z F E P
        hHFive hHState hHMap hHExact hDHead hDState hZState
        hDMap hDExact hZMap hZExact hFMap hEState)

#print axioms phase2_u9_eight_fifteen_seven_source_one_cut
end B581U9SevenSourceOneCut
end UniformCapLeftTailDynamics
