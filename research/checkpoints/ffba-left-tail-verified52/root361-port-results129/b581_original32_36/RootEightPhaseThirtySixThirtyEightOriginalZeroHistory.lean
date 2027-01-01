import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightOriginalZeroPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightFortyOriginalZeroHistory
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! Original36 and original38 act on the SAME phase37 source.
The complete earlier original38/40/42/44/46/48 record is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEightSixteenPrefix PhaseEighteenPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseThirtyThreeTwelveFortyFiveHeads
open PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSevenLaterSources
open PhaseFortyFortyTwoOriginalZeroPullback
open PhaseThirtyEightFortyOriginalZeroPullback
open PhaseThirtyEightFortyOriginalZeroHistory
open PhaseThirtySixThirtyEightOriginalZeroPullback
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseThirtySixThirtyEightOriginalZeroHistory

private theorem eleven_late_six (w a k d qd x f y qy : Nat)
    (h : TwelveLateRows w a k d qd x f y qy) (ha : a=11) :
    w=6 := by
  rcases h with h|h|h|h
  all_goals omega

private theorem padding_twelve (q : Nat) (hq : q≤1) :
    (12+q)%10=2+q := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases hqs with rfl|rfl
  all_goals decide

structure OriginalZeroThirtySixThirtyEightData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : OriginalZeroThirtyEightFortyData Q C X
  complete_head12 : Head12CompleteTrace Q
  joint :
    ∃ (S A39 C41 U T Z D : List Nat) (d b k c : Nat),
      Q 37=8::6::S ∧ S=(Q 37).tail.tail ∧ bounded S ∧
      exitCarry S.reverse 0=0 ∧ exitCarry S 0=0 ∧
      paddedScan (Q 36) 0 0 (3+exitCarry (Q 36).reverse 0) 2=Q 37++[4] ∧
      Terminal16State (S++[4,10]) 1 ∧
      Q 39=11::6::A39 ∧ A39=10::13::k::Z ∧
      paddedScan (aligned S 0 0) 1 0
        (2+exitCarry (aligned S 0 0).reverse 0) 8=6::A39 ∧
      Q 41=10::7::C41 ∧ C41=6::9::b::T ∧
      Q 43=6::7::9::12::d::U ∧
      OriginalThirtySixThirtyEightCut S Z k c D ∧
      OriginalThirtyEightFortyCut A39 T 9 b k Z ∧
      OriginalFortyTwoCut C41 U 9 12 d 9 b T

theorem original_k7_zero_two_earlier38_rows
    (Q : Nat → List Nat) (C X : List Nat)
    (h : OriginalZeroThirtyEightFortyData Q C X) :
    OriginalZeroThirtySixThirtyEightData Q C X := by
  have hComplete : Head12CompleteTrace Q := h.earlier.earlier.original_opening.1
  obtain ⟨h33head,h31,h37terminal,h40trace,h41trace,h46trace,h46inner,
    hPreimage,hTerminal,hLate,hCoupled⟩ := hComplete
  obtain ⟨R38,A39,C41,U,T,Z,d,b,k,hR38,h38,h39,hFull38,hAState,
    h41,hC41word,h43,hTr,hbd,hCut40,hCut42⟩ := h.joint
  have hHead39 : (Q 39).headD 0=11 := by
    simpa only [h39,List.headD_cons]
  have hSix : (Q 37).tail.headD 0=6 :=
    eleven_late_six _ _ _ _ _ _ _ _ _ hLate.2.1 hHead39
  obtain ⟨T37,Rsrc,L39,h37,hT37,hT37ne,hT37f,hT37r,hRword,hRsrc,h38src,
    hLword,hL39,h39src,hL39f,hL39r,h40aligned,h40bounded,h37f1,h37f0,
    hTerminalPair,hTerminalState,h37last,h37prefix⟩ := h.original37_40.2
  have hTHead : T37.headD 0=6 := by
    simpa only [h37,List.tail_cons] using hSix
  obtain ⟨s0,S,hTword⟩ := List.exists_cons_of_ne_nil hT37ne
  have hs0 : s0=6 := by simpa only [hTword,List.headD_cons] using hTHead
  have hTword6 : T37=6::S := by simpa only [hs0] using hTword
  have h37word : Q 37=8::6::S := by simpa only [hTword6] using h37
  have hSCanonical : S=(Q 37).tail.tail := by
    simp only [h37word,List.tail_cons]
  have hS : bounded S := fun n hn => hT37 n
    (by rw [hTword6]; exact List.mem_cons_of_mem 6 hn)
  have hSr : exitCarry S.reverse 0=0 := by
    simpa only [h37word,List.tail_cons] using hLate.1
  have hSf : exitCarry S 0=0 := by
    simpa only [hTword6,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hT37f
  have hRsrcword : Rsrc=12::aligned S 0 0 := by
    calc
      Rsrc=aligned (6::S) 0 0 := by simpa only [hTword6] using hRword
      _=12::aligned S 0 0 := by
        simpa only [hSr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv] using aligned_cons 6 S 0 0
  have hI : bounded (aligned S 0 0) := fun n hn => hRsrc n
    (by rw [hRsrcword]; exact List.mem_cons_of_mem 12 hn)
  have hq : exitCarry (aligned S 0 0).reverse 0≤1 :=
    exit_bound (aligned S 0 0).reverse 0 (by decide)
      (fun n hn => hI n (List.mem_reverse.mp hn))
  have hPad := padding_twelve (exitCarry (aligned S 0 0).reverse 0) hq
  have hLsame : L39=11::6::A39 := h39src.symm.trans h39
  have hFull38src : paddedScan Rsrc 1 0
      (7+exitCarry Rsrc.reverse 0) 8=11::6::A39 := by
    have hh : phase8Prefix Rsrc 8=11::6::A39 := hLword.symm.trans hLsame
    simpa only [phase8Prefix,paddedScan] using hh
  have hSource38 : paddedScan (aligned S 0 0) 1 0
      (2+exitCarry (aligned S 0 0).reverse 0) 8=6::A39 := by
    have hh := congrArg List.tail hFull38src
    rw [hRsrcword,padded_scan_cons] at hh
    simpa only [List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
  obtain ⟨h31b,h31f,h31r,h32word,h32b,h32map,h33b,h34word,h33f,h33r,
    h34b,h34map,h35b,h36word,h35f,h35r,h36b,h36map,h37b,h37aligned,
    h37reverse,h37ne,h37head,h37tail⟩ := h.original37_40.1
  have hFull36 : paddedScan (Q 36) 0 0
      (3+exitCarry (Q 36).reverse 0) 2=Q 37++[4] := by
    simpa only [phase18Prefix,paddedScan] using h36map
  have h37State : Terminal16State (Q 37++[4,10]) 3 := by
    have hh := padded_terminal16_state (Q 36) (Q 37++[4]) 0 0
      (3+exitCarry (Q 36).reverse 0) 2 3 h36b
      (by decide) (by decide) (by decide) (by simp only [Nat.add_zero]) hFull36.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hSixState : Terminal16State ((6::S)++[4,10]) 5 :=
    terminal16_normal_step ((6::S)++[4,10]) 3 8
      (by simpa only [h37word,List.cons_append] using h37State)
      (by decide) (by decide)
  have hSState : Terminal16State (S++[4,10]) 1 :=
    terminal16_normal_step (S++[4,10]) 5 6
      (by simpa only [List.cons_append] using hSixState)
      (by decide) (by decide)
  have hCurrent38 : paddedScan (aligned S 0 0) 1 0
      (2+exitCarry (aligned S 0 0).reverse 0) 8=6::10::13::k::Z := by
    simpa only [hCut40.source_word] using hSource38
  obtain ⟨c,D,hCut38⟩ := phase36_phase38_original_zero_pullback
    S Z k hS hI hSr hSf hSState hCurrent38
  exact
    { earlier := h
      complete_head12 := hComplete
      joint := ⟨S,A39,C41,U,T,Z,D,d,b,k,c,h37word,hSCanonical,hS,hSr,hSf,
        hFull36,hSState,h39,hCut40.source_word,hSource38,h41,hC41word,h43,
        hCut38,hCut40,hCut42⟩ }

#print axioms original_k7_zero_two_earlier38_rows
end PhaseThirtySixThirtyEightOriginalZeroHistory
end UniformCapLeftTailDynamics
