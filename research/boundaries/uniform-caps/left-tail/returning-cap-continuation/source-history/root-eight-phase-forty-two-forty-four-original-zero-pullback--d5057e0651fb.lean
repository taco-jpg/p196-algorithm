import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTwoFortyFourZeroPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFortyEightOriginalZeroCoupling

/-! SAME original Q41/Q43/44 pullback of every retained zero-port mode.
The complete coupled46/48 history and original42 producer are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier
open PhaseFortyTwoFortyFourZeroPullback
open PhaseFortySixFortyEightOriginalZeroCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFortyTwoFortyFourOriginalZeroPullback

private theorem opening_tail_one (l r : Nat)
    (hl : l=9 ∨ l=14) (hr : r≤1)
    (h : l%10+(l+r)%10=9) : r=1 := by
  have hh : r=0 ∨ r=1 := by omega
  rcases hl with rfl | rfl
  all_goals rcases hh with rfl | rfl
  all_goals simp_all only [Nat.reduceAdd,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem opening_normal (l : Nat) (hl : l=9 ∨ l=14) :
    6≤l ∧ l≤6+9 := by rcases hl with rfl | rfl <;> decide

private theorem nine_reverse_zero (r : Nat) (hr : r≤1)
    (h : (9+r)/10=0) : r=0 := by omega

private theorem state42_balance (r : Nat) : (5+r)+1=6+r := by omega

structure OriginalZeroEarlierPullbackData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : OriginalZeroCoupledData Q C X
  original_opening : SevenContinuationTrace Q
  original42 : SevenPhase42LowerTrace Q
  joint :
    ∃ (C41 N42 L M P V A E : List Nat) (l x y a d : Nat),
      Q 41=10::7::C41 ∧ exitCarry C41 0=1 ∧
      exitCarry C41.reverse 1=0 ∧ N42=aligned C41 0 1 ∧
      bounded N42 ∧ Q 42=1::15::N42 ∧
      phase42AfterFifteen N42=L++[4] ∧
      Q 43=6::7::L ∧ L=l::A ∧
      Q 43=6::7::l::a::d::E ∧
      Terminal16State (L++[4,10]) 6 ∧
      Q 44=12::15::M ∧ M=9::aligned A (l/10) 0 ∧
      Q 45=8::9::5::P ∧ P=x::y::V ∧ OriginalPair x y ∧
      bounded A ∧ exitCarry A.reverse 0=1 ∧
      exitCarry A (l/10)=0 ∧
      Terminal16State (A++[4,10]) (l-6) ∧
      bounded (aligned A (l/10) 0) ∧
      exitCarry (aligned A (l/10) 0).reverse 0=0 ∧
      paddedScan (aligned A (l/10) 0) 1 0 9 8=P++[16] ∧
      EarlierZeroPrefixCut A V l x y a d E

theorem original_k7_zero_earlier42_pullback
    (Q : Nat → List Nat) (C X : List Nat)
    (hCoupled : OriginalZeroCoupledData Q C X)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    OriginalZeroEarlierPullbackData Q C X := by
  have hLowerPair := returning_phase43_seven_phase42_lower
    Q hCoupled.earlier.earlier.returning hsix hp hk7
  have hLower := hLowerPair.2
  obtain ⟨C41,N42,L42,h41,hC41same,hC41ne,hC41f,hC41r,hN42word,
    hN42,hN42ne,h42,h43Lower,hL42,hL42ne,h42whole,h42map,
    hN42len,hL42len,hL42low,h43low⟩ := hLower
  obtain ⟨z,Cout,T,P,V,hz,h49,h47,hT,hTr,hTState,hTI,h48,hEarlier,
    h45,hP,hPr,hPState,hPI,h46,hV,hModes⟩ := hCoupled.joint
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45Earlier,h46Earlier,h47Earlier,
    h48Earlier,h49Earlier,hL,hM,hW,hN,hZ,hY,hH,
    hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46old,h48old,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ :=
      hEarlier.earlier
  have hLsame : L42=L :=
    (List.cons.inj (List.cons.inj (h43Lower.symm.trans h43)).2).2
  have h42same : phase42AfterFifteen N42=L++[4] := by
    simpa only [hLsame] using h42map
  have h42scan : paddedScan N42 1 0
      (5+exitCarry N42.reverse 0) 2=L++[4] := by
    simpa only [phase42AfterFifteen,paddedScan] using h42same
  have hLState : Terminal16State (L++[4,10]) 6 := by
    have hh := padded_terminal16_state N42 (L++[4]) 1 0
      (5+exitCarry N42.reverse 0) 2 6 hN42
      (by decide) (by decide) (by decide)
      (state42_balance (exitCarry N42.reverse 0)) h42scan.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  obtain ⟨h45Five,h43Heads,h44Nine,h44Reverse,h45Following,
    h46Eleven,h47Eleven,h47Reverse,h48Three,h48Reverse,h49Reverse⟩ :=
      hEarlier.opening_facts
  have hLHeads : L.headD 0=9 ∨ L.headD 0=14 := by
    simpa only [h43,List.tail_cons] using h43Heads
  have hMHead : M.headD 0=9 := by
    simpa only [h44word,List.tail_cons,List.headD_cons] using h44Nine
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [h44word,List.tail_cons] using h44Reverse
  obtain ⟨l,A,hLword⟩ := List.exists_cons_of_ne_nil hLne
  have hl : l=9 ∨ l=14 := by
    simpa only [hLword,List.headD_cons] using hLHeads
  have hA : bounded A := fun n hn => hL n
    (by rw [hLword]; exact List.mem_cons_of_mem l hn)
  have hArBit : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun n hn => hA n (List.mem_reverse.mp hn))
  have hMshape : M=(l%10+(l+exitCarry A.reverse 0)%10)::
      aligned A (l/10) 0 := by
    have hh : M=aligned (l::A) 0 0 := by simpa only [hLword] using hMdef
    exact hh.trans (by simpa only [Nat.add_zero] using aligned_cons l A 0 0)
  have hDigit : l%10+(l+exitCarry A.reverse 0)%10=9 := by
    simpa only [hMshape,List.headD_cons] using hMHead
  have hAr : exitCarry A.reverse 0=1 :=
    opening_tail_one l (exitCarry A.reverse 0) hl hArBit hDigit
  let B := aligned A (l/10) 0
  have hMword : M=9::B := by simpa only [B,hDigit] using hMshape
  have hB : bounded B := fun n hn => hM n
    (by rw [hMword]; exact List.mem_cons_of_mem 9 hn)
  have hBrBit : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  have hBrQuot : (9+exitCarry B.reverse 0)/10=0 := by
    simpa only [hMword,List.reverse_cons,exit_append,exitCarry] using hMr
  have hBr : exitCarry B.reverse 0=0 :=
    nine_reverse_zero (exitCarry B.reverse 0) hBrBit hBrQuot
  have hAf : exitCarry A (l/10)=0 := by
    simpa only [hLword,exitCarry,Nat.add_zero] using hLf
  have hNormal := opening_normal l hl
  have hAState : Terminal16State (A++[4,10]) (l-6) :=
    terminal16_normal_step (A++[4,10]) 6 l
      (by simpa only [hLword,List.cons_append] using hLState) hNormal.1 hNormal.2
  have hWword : W=5::P :=
    (List.cons.inj (List.cons.inj (h45Earlier.symm.trans h45)).2).2
  have h44full : paddedScan M 1 0 (5+exitCarry M.reverse 0) 8=
      (5::P)++[16] := by
    simpa only [sevenFollowingResidual,paddedScan,hWword,Nat.reduceAdd] using h44
  have h44cut : paddedScan B 1 0 9 8=P++[16] := by
    have hh := h44full
    rw [hMr,hMword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,hBr,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using congrArg List.tail hh
  have hOut : ∃ x y a d E, P=x::y::V ∧ OriginalPair x y ∧
      EarlierZeroPrefixCut A V l x y a d E := by
    rcases hModes with hFirst | hSecond | hThird
    · have hNew := phase44_original_zero_prefix_pullback A V l 11 4
        hl (by decide) hA hB hAr hAf hAState hBr
        (by simpa only [hFirst.1] using h44cut)
      obtain ⟨a,d,E,hNew⟩ := hNew
      exact ⟨11,4,a,d,E,hFirst.1,by decide,hNew⟩
    · have hNew := phase44_original_zero_prefix_pullback A V l 15 10
        hl (by decide) hA hB hAr hAf hAState hBr
        (by simpa only [hSecond.1] using h44cut)
      obtain ⟨a,d,E,hNew⟩ := hNew
      exact ⟨15,10,a,d,E,hSecond.1,by decide,hNew⟩
    · have hNew := phase44_original_zero_prefix_pullback A V l 15 14
        hl (by decide) hA hB hAr hAf hAState hBr
        (by simpa only [hThird.1] using h44cut)
      obtain ⟨a,d,E,hNew⟩ := hNew
      exact ⟨15,14,a,d,E,hThird.1,by decide,hNew⟩
  obtain ⟨x,y,a,d,E,hPV,hMode,hPull⟩ := hOut
  have h43full : Q 43=6::7::l::a::d::E := by
    simpa only [hLword,hPull.source_word] using h43
  exact
    { earlier := hCoupled
      original_opening := hLowerPair.1
      original42 := hLowerPair.2
      joint := ⟨C41,N42,L,M,P,V,A,E,l,x,y,a,d,
        h41,hC41f,hC41r,hN42word,hN42,h42,h42same,h43,hLword,h43full,
        hLState,h44word,hMword,h45,hPV,hMode,hA,hAr,hAf,hAState,hB,hBr,h44cut,hPull⟩ }

#print axioms original_k7_zero_earlier42_pullback
end PhaseFortyTwoFortyFourOriginalZeroPullback
end UniformCapLeftTailDynamics
