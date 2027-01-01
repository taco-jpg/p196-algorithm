import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySixFourThreePreimage

/-! Attach the three surviving source rows to the SAME original Q45/Q47.
The state10 premise is derived from the actual phase44 map at M.head9.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenEvenOpening PhaseFortyThreeSevenEightOpeningSources
open PhaseFortySixFourThreePreimage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFortySixFourThreeActualPreimage

structure FourThreeEarlierData (Q : Nat → List Nat) (T : List Nat) : Prop where
  earlier : SevenSevenEarlierTrace Q
  opening : SevenEvenOpeningTrace Q
  opening_facts : SevenEightOpeningFacts Q
  actual_preimage :
    ∃ P : List Nat, Q 45=8::9::5::P ∧ bounded P ∧
      exitCarry P.reverse 1=1 ∧ Terminal16State (P++[16,16]) 10 ∧
      bounded (aligned P 0 1) ∧
      paddedScan (aligned P 0 1) 1 1
        (1+exitCarry (aligned P 0 1).reverse 1) 4=4::3::T ∧
      (∃ V : List Nat, bounded V ∧
      ((P=11::4::V ∧ exitCarry V.reverse 1=1 ∧
        Terminal16State (V++[16,16]) 3 ∧ bounded (aligned V 0 1) ∧
        paddedScan (aligned V 0 1) 1 1
          (exitCarry (aligned V 0 1).reverse 1) 4=T) ∨
       (P=15::10::V ∧ exitCarry V.reverse 1=0 ∧
        Terminal16State (V++[16,16]) 5 ∧ bounded (aligned V 1 1) ∧
        paddedScan (aligned V 1 1) 0 1
          (1+exitCarry (aligned V 1 1).reverse 1) 4=T) ∨
       (P=15::14::V ∧ exitCarry V.reverse 1=1 ∧
        Terminal16State (V++[16,16]) 9 ∧ bounded (aligned V 1 1) ∧
        paddedScan (aligned V 1 1) 1 1
          (exitCarry (aligned V 1 1).reverse 1) 4=T)))

theorem returning_phase47_four_three_actual_preimage
    (Q : Nat → List Nat) (T : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8)
    (h47word : Q 47=16::11::4::3::T) :
    FourThreeEarlierData Q T := by
  have hKeep := returning_phase43_seven_eight_opening_five
    Q hReturn hsix hp hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hKeep.1.1.1.1.2
  have hEven : SevenEvenOpeningTrace Q := hKeep.2.2.1
  have hOpening : SevenEightOpeningFacts Q := hKeep.2.2.2
  have hEarlierKeep := hEarlier
  have hEvenKeep := hEven
  have hOpeningKeep := hOpening
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,h45,h46word,h47,h48word,h49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,hq,hr,he,
    hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,hMap46,hMap48,
    hAP,hKP,hDK,hRK,hRows⟩ := hEven
  obtain ⟨h45Five,h43Heads,h44Nine,h44Reverse,h45Following,
    h46Eleven,h47Eleven,h47Reverse,h48Three,h48Reverse,h49Reverse⟩ := hOpening
  have hw : w=5 := by
    simpa only [h45,List.tail_cons,List.headD_cons] using h45Five
  have hn : n=11 := by
    simpa only [h47,List.tail_cons,List.headD_cons] using h47Eleven
  have h45actual : Q 45=8::9::5::P := by simpa only [hw] using h45
  have h47actual : Q 47=16::11::K := by simpa only [hn] using h47
  have hKword : K=4::3::T :=
    (List.cons.inj (List.cons.inj (h47actual.symm.trans h47word)).2).2
  have hPr : exitCarry P.reverse 1=1 := by
    simpa only [h45actual,List.tail_cons] using h45Following
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45Earlier,h46Earlier,h47Earlier,
    h48Earlier,h49Earlier,hL,hM,hW,hN,hZ,hY,hH,
    hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46,h48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hWword : W=5::P :=
    (List.cons.inj (List.cons.inj (h45Earlier.symm.trans h45actual)).2).2
  have hMhead : M.headD 0=9 := by
    simpa only [h44word,List.tail_cons,List.headD_cons] using h44Nine
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [h44word,List.tail_cons] using h44Reverse
  obtain ⟨m,B,hMshape⟩ := List.exists_cons_of_ne_nil hMne
  have hm : m=9 := by simpa only [hMshape,List.headD_cons] using hMhead
  have hMword : M=9::B := by simpa only [hm] using hMshape
  have hB : bounded B := fun x hx => hM x
    (by rw [hMword]; exact List.mem_cons_of_mem 9 hx)
  have hBrBit : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hBquot : (9+exitCarry B.reverse 0)/10=0 := by
    simpa only [hMword,List.reverse_cons,exit_append,exitCarry] using hMr
  have hBr : exitCarry B.reverse 0=0 := by omega
  have h44full : paddedScan M 1 0 (5+exitCarry M.reverse 0) 8=
      (5::P)++[16] := by
    simpa only [sevenFollowingResidual,paddedScan,hWword,Nat.reduceAdd] using h44
  have h44cut : paddedScan B 1 0 9 8=P++[16] := by
    have hc := h44full
    rw [hMr,hMword,padded_scan_cons] at hc
    simpa only [List.cons_append,List.tail_cons,hBr,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using congrArg List.tail hc
  have hStateP : Terminal16State (P++[16,16]) 10 := by
    have hs := padded_terminal16_state B (P++[16]) 1 0 9 8 10
      hB (by decide) (by decide) (by decide) (by omega) h44cut.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have hAbit : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hElevenPort : exitCarry (11::A).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hElevenMod : (11+exitCarry A.reverse 1)%10=
      1+exitCarry A.reverse 1 := by omega
  have h46actual : 11::4::3::T=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn,hKword] using hMap46
  have h46full : paddedScan (11::A) 1 1
      (8+exitCarry (11::A).reverse 1) 4=11::4::3::T := by
    simpa only [sevenPhase46Residual,paddedScan,Nat.reduceMul,
      Nat.reduceAdd,Nat.add_zero] using h46actual.symm
  have h46cut : paddedScan A 1 1 (1+exitCarry A.reverse 1) 4=4::3::T := by
    have hc := h46full
    rw [hElevenPort,padded_scan_cons] at hc
    simpa only [List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hElevenMod] using
      congrArg List.tail hc
  have hI : bounded (aligned P 0 1) := by simpa only [hAword] using hA
  have hOriginalMap : paddedScan (aligned P 0 1) 1 1
      (1+exitCarry (aligned P 0 1).reverse 1) 4=4::3::T := by
    simpa only [hAword] using h46cut
  have hNew := phase46_four_three_state_ten_preimage
    P T hP hI hPr hStateP hOriginalMap
  exact
    { earlier := hEarlierKeep
      opening := hEvenKeep
      opening_facts := hOpeningKeep
      actual_preimage := ⟨P,h45actual,hP,hPr,hStateP,hI,hOriginalMap,hNew⟩ }

#print axioms returning_phase47_four_three_actual_preimage
end PhaseFortySixFourThreeActualPreimage
end UniformCapLeftTailDynamics
