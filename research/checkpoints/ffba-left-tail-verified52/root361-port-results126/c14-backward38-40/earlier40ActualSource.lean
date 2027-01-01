import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightFortyOriginalZeroPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyFortyTwoOriginalZeroHistory
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal

/-! The actual original38 map gives state3 on the SAME original39 tail.
The full original40/full42/full44/full46/full48 history is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEightSixteenPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyTwoFortyFourZeroPullback
open PhaseFortyTwoFortyFourOriginalZeroPullback
open PhaseFortyFortyTwoOriginalZeroPullback
open PhaseFortyFortyTwoOriginalZeroHistory
open PhaseThirtyEightFortyOriginalZeroPullback
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseThirtyEightFortyOriginalZeroHistory

private theorem prior_target_pair (a d v b r : Nat)
    (h : SurvivingRows 6 9 a d v b r) : TargetPair v b := by
  rcases h with h|h|h|h|h
  all_goals unfold TargetPair
  all_goals omega

private theorem prior_nine_rows (a d b r : Nat)
    (h : SurvivingRows 6 9 a d 9 b r) :
    a=12 ∧ r=0 ∧ ((b=8 ∧ d=16) ∨ (b=9 ∧ d=18)) := by
  rcases h with h|h|h|h|h
  all_goals omega

private theorem prior_fortyfive_modes (l x y a d e : Nat)
    (h : EarlierRows l x y a d e) (hl : l=9) (ha : a=12)
    (hd : d=16 ∨ d=18) : x=15 ∧ (y=10 ∨ y=14) := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals omega

private theorem state38_balance (r : Nat) : (7+r)+1=8+r := by omega

structure OriginalZeroThirtyEightFortyData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : OriginalZeroFortyTwoFiveRowsData Q C X
  original37_40 : PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q
  phase45_modes :
    ∃ V, Q 45=8::9::5::15::10::V ∨ Q 45=8::9::5::15::14::V
  joint :
    ∃ (R38 A39 C41 U T Z : List Nat) (d b k : Nat),
      bounded R38 ∧ Q 38=R38++[8] ∧ Q 39=11::6::A39 ∧
      paddedScan R38 1 0 (7+exitCarry R38.reverse 0) 8=11::6::A39 ∧
      Terminal16State (A39++[16]) 3 ∧
      Q 41=10::7::C41 ∧ C41=6::9::b::T ∧
      Q 43=6::7::9::12::d::U ∧
      exitCarry T.reverse 1=0 ∧ ((b=8 ∧ d=16) ∨ (b=9 ∧ d=18)) ∧
      OriginalThirtyEightFortyCut A39 T 9 b k Z ∧
      OriginalFortyTwoCut C41 U 9 12 d 9 b T

theorem original_k7_zero_three_earlier40_rows
    (Q : Nat → List Nat) (C X : List Nat)
    (h : OriginalZeroFortyTwoFiveRowsData Q C X) :
    OriginalZeroThirtyEightFortyData Q C X := by
  have hReturn := h.earlier.earlier.earlier.earlier.returning
  have h37_40 := returning_phase37_forty_terminal_trace Q hReturn
  obtain ⟨B40,C41,U,a,d,v,b,T,hB40,hC41,h40,h41,hCword,h43,
    hFull40,hCState,hCut42⟩ := h.joint
  obtain ⟨A39,B40src,C40,h39,hA39same,hA39,hA39ne,hA39r,h40src,
    hB40word,hB40src,hB40ne,h41src,hC40same,hC40,hC40ne,hC40f,hC40r,
    h40whole,h40map,h40length,hC40lo,hC40hi,hC40five⟩ := h.original40
  have hCsame : C40=C41 :=
    (List.cons.inj (List.cons.inj (h41src.symm.trans h41)).2).2
  have hAImage : bounded (aligned A39 0 1) := by
    simpa only [hB40word] using hB40src
  have hFull40A : paddedScan (aligned A39 0 1) 1 1
      (4+exitCarry (aligned A39 0 1).reverse 1) 4=(6::v::b::T)++[10] := by
    simpa only [phase40AfterFourteen,paddedScan,hB40word,hCsame,hCword] using h40map
  obtain ⟨T37,R38,L39,h37,hT37,hT37ne,hT37f,hT37r,hR38word,hR38,h38,
    hL39word,hL39,h39eq,hL39f,hL39r,h40aligned,h40bounded,h37f1,h37f0,
    hTerminalPair,hTerminalState,h37last,h37prefix⟩ := h37_40.2
  have hL39exact : L39=11::6::A39 := h39eq.symm.trans h39
  have hFull38 : paddedScan R38 1 0 (7+exitCarry R38.reverse 0) 8=
      11::6::A39 := by
    have hh : phase8Prefix R38 8=11::6::A39 := hL39word.symm.trans hL39exact
    simpa only [phase8Prefix,paddedScan] using hh
  have h39State : Terminal16State ((11::6::A39)++[16]) 8 := by
    have hh := padded_terminal16_state R38 (11::6::A39) 1 0
      (7+exitCarry R38.reverse 0) 8 8 hR38
      (by decide) (by decide) (by decide)
      (state38_balance (exitCarry R38.reverse 0)) hFull38.symm
    simpa only [Nat.reduceAdd] using hh
  have hSixState : Terminal16State ((6::A39)++[16]) 3 :=
    terminal16_normal_step ((6::A39)++[16]) 8 11
      (by simpa only [List.cons_append] using h39State) (by decide) (by decide)
  have hAState : Terminal16State (A39++[16]) 3 :=
    terminal16_normal_step (A39++[16]) 3 6
      (by simpa only [List.cons_append] using hSixState) (by decide) (by decide)
  have hA39f : exitCarry A39 0=1 := by
    simpa only [hL39exact,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hL39f
  have hPair := prior_target_pair a d v b (exitCarry T.reverse 1) hCut42.rows
  obtain ⟨k,Z,hCut40⟩ := phase38_phase40_original_zero_pullback
    A39 T v b hA39 hAImage hA39r hA39f hAState hPair hFull40A
  have hv9 := hCut40.target_first
  have hPrior9 : SurvivingRows 6 9 a d 9 b (exitCarry T.reverse 1) := by
    simpa only [hv9] using hCut42.rows
  obtain ⟨ha12,hTr,hbd⟩ := prior_nine_rows a d b (exitCarry T.reverse 1) hPrior9
  have hCword9 : C41=6::9::b::T := by simpa only [hv9] using hCword
  have h43twelve : Q 43=6::7::9::12::d::U := by
    simpa only [ha12] using h43
  have hCut40nine : OriginalThirtyEightFortyCut A39 T 9 b k Z := by
    simpa only [hv9] using hCut40
  have hCut42nine : OriginalFortyTwoCut C41 U 9 12 d 9 b T := by
    simpa only [ha12,hv9] using hCut42
  have h45modes : ∃ V, Q 45=8::9::5::15::10::V ∨
      Q 45=8::9::5::15::14::V := by
    obtain ⟨C41o,N42,L,M,P,V,A,E,l,x,y,ao,do_,h41o,hCfo,hCro,hNword,
      hN,h42,h42map,h43o,hLword,h43all,hLState,h44,hMword,h45,hPword,
      hPairOld,hA,hAr,hAf,hAStateOld,hAI,hAIr,h44map,hOld⟩ := h.earlier.joint
    have hWords := h43all.symm.trans h43twelve
    have hTail2 := (List.cons.inj (List.cons.inj hWords).2).2
    have hl : l=9 := (List.cons.inj hTail2).1
    have hTail3 := (List.cons.inj hTail2).2
    have hao : ao=12 := (List.cons.inj hTail3).1
    have hdo : do_=d := (List.cons.inj (List.cons.inj hTail3).2).1
    have hd : d=16 ∨ d=18 := by
      rcases hbd with h8|h9
      · exact Or.inl h8.2
      · exact Or.inr h9.2
    have hdoCases : do_=16 ∨ do_=18 := by simpa only [hdo] using hd
    obtain ⟨hx15,hy⟩ := prior_fortyfive_modes l x y ao do_
      (exitCarry E.reverse 0) hOld.rows hl hao hdoCases
    refine ⟨V,?_⟩
    rcases hy with hy10|hy14
    · exact Or.inl (by simpa only [hPword,hx15,hy10] using h45)
    · exact Or.inr (by simpa only [hPword,hx15,hy14] using h45)
  exact
    { earlier := h
      original37_40 := h37_40
      phase45_modes := h45modes
      joint := ⟨R38,A39,C41,U,T,Z,d,b,k,hR38,h38,h39,hFull38,hAState,
        h41,hCword9,h43twelve,hTr,hbd,hCut40nine,hCut42nine⟩ }

#print axioms original_k7_zero_three_earlier40_rows
end PhaseThirtyEightFortyOriginalZeroHistory
end UniformCapLeftTailDynamics
