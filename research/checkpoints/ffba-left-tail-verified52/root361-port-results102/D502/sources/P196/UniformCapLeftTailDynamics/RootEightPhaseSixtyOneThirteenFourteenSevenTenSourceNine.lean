import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenSevenTen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoSevenTenSourceNine

/-! SAME C14 T10 history forces the canonical earlier phase51
source prefix7,10,9. Its full prior carrier, both T10 rows, independent
image outlet, literal state1 and exact phase52 residual are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFourteenSevenTen PhaseFiftyTwoSevenTenSourceNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenSevenTenSourceNine

private theorem six_seven_word_impossible (C C2 : List Nat)
    (hSix : C=14::6::C2) (hSeven : C=14::7::C2) : False := by
  have hh := hSix.symm.trans hSeven
  have h67 : (6:Nat)=7 := (List.cons.inj (List.cons.inj hh).2).1
  exact (by decide : ¬((6:Nat)=7)) h67

private theorem nine_target_bit (q : Nat) (h : 9=9+q) : q=0 := by omega
private theorem ten_target_bit (q : Nat) (h : 10=9+q) : q=1 := by omega

structure ThirteenFourteenSevenTenSourceNineData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat) : Prop where
  earlier : ThirteenFourteenSevenTenData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1
  word51_following : Y=9::Y.tail
  word51 : X=7::10::9::Y.tail
  bounded51_tail : bounded Y.tail
  image51_tail_bounded : bounded (aligned Y.tail 1 1)
  reverse51_tail : exitCarry Y.tail.reverse 1=0
  forward51_tail : exitCarry Y.tail 1=1
  nonempty51_tail : Y.tail≠[]
  state51_tail : Terminal16State (Y.tail++[16,16]) 1
  head53_following : C2.headD 0=9+exitCarry (aligned Y.tail 1 1).reverse 1
  residual52 : paddedScan (aligned Y.tail 1 1) 0 1
    ((9+exitCarry (aligned Y.tail 1 1).reverse 1)%10) 4=C2.tail++[10]
  rows :
    (C2=9::C3 ∧ exitCarry (aligned Y.tail 1 1).reverse 1=0 ∧
      paddedScan (aligned Y.tail 1 1) 0 1 9 4=C3++[10]) ∨
    (C2=10::C3 ∧ exitCarry (aligned Y.tail 1 1).reverse 1=1 ∧
      paddedScan (aligned Y.tail 1 1) 0 1 0 4=C3++[10])

theorem fourteen_seven_ten_forces_source_nine
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat)
    (h : ThirteenFourteenSevenTenData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1) :
    ThirteenFourteenSevenTenSourceNineData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 := by
  have hFollowing := h.earlier
  have h52Data := hFollowing.earlier
  have hDeep := h52Data.earlier
  have hCommon :
      ((C2=9::C3 ∧ exitCarry C3.reverse 1=1) ∨
       (C2=10::C3 ∧ exitCarry C3.reverse 1=0)) ∧
      exitCarry D3.reverse 0=0 ∧ E2=10::E3 ∧ exitCarry E3.reverse 1=1 := by
    rcases h.rows with hNine|hTen
    · obtain ⟨hC,hCr,hDr,hE,hEr,_,_,_,_⟩ := hNine
      exact ⟨Or.inl ⟨hC,hCr⟩,hDr,hE,hEr⟩
    · obtain ⟨hC,hCr,hDr,hE,hEr,_,_,_⟩ := hTen
      exact ⟨Or.inr ⟨hC,hCr⟩,hDr,hE,hEr⟩
  obtain ⟨hCWords,hD3Zero,hEWord,hE3One⟩ := hCommon
  have hEReverse : exitCarry E2.reverse 1=1 := by
    simp only [hEWord,List.reverse_cons,exit_append,exitCarry,hE3One,
      Nat.reduceAdd,Nat.reduceDiv]
  have hCRows : (C2.headD 0=9 ∧ exitCarry C2.tail.reverse 1=1) ∨
      (C2.headD 0=10 ∧ exitCarry C2.tail.reverse 1=0) := by
    rcases hCWords with hNine|hTen
    · exact Or.inl ⟨by simp only [hNine.1,List.headD_cons],
        by simpa only [hNine.1,List.tail_cons] using hNine.2⟩
    · exact Or.inr ⟨by simp only [hTen.1,List.headD_cons],
        by simpa only [hTen.1,List.tail_cons] using hTen.2⟩
  have hDHead : D2.headD 0=7 := by
    simp only [hFollowing.word55,List.headD_cons]
  have hDTail : exitCarry D2.tail.reverse 0=0 := by
    simpa only [hFollowing.word55,List.tail_cons] using hD3Zero
  have hEHead : E2.headD 0=10 := by simp only [hEWord,List.headD_cons]
  have hETail : exitCarry E2.tail.reverse 1=1 := by
    simpa only [hEWord,List.tail_cons] using hE3One
  rcases hDeep.rows with hSix|hSeven
  · have hh : (1:Nat)=0 := hEReverse.symm.trans hSix.2.2.2.1
    exact False.elim ((by decide : ¬((1:Nat)=0)) hh)
  · obtain ⟨hC7,hD7,hE8,hE2r,hCS,hDS,hES,h54,h56,h58⟩ := hSeven
    rcases h52Data.rows with hSixY|hSevenY
    · exact False.elim (six_seven_word_impossible C C2 hSixY.1 hC7)
    · obtain ⟨hCY,hXWord,hYI,hYr,hYf,hYS,h52⟩ := hSevenY
      obtain ⟨hYWord,hYt,hYtI,hYtr,hYtn,hYtS,hTarget,hResidual⟩ :=
        phase52_ten_history_forces_nine Y C2 D2 E2
          h52Data.bounded51_following hDeep.bounded53_following
          hDeep.bounded55_following hDeep.bounded57_following hYI
          hDeep.image53_following_bounded hDeep.image55_following_bounded
          hYr hYS hCRows hDHead hDTail hEHead hETail h52 h54 h56
      have hWholeX : X=7::10::9::Y.tail :=
        hXWord.trans (congrArg (fun W : List Nat => 7::10::W) hYWord)
      have hYtf : exitCarry Y.tail 1=1 := by
        have hForwardTransport : exitCarry (9::Y.tail) 1=1 :=
          Eq.mp (congrArg (fun W : List Nat => exitCarry W 1=1) hYWord) hYf
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForwardTransport
      refine {
        earlier := h
        word51_following := hYWord
        word51 := hWholeX
        bounded51_tail := hYt
        image51_tail_bounded := hYtI
        reverse51_tail := hYtr
        forward51_tail := hYtf
        nonempty51_tail := hYtn
        state51_tail := hYtS
        head53_following := hTarget
        residual52 := hResidual
        rows := ?_ }
      rcases hCWords with hNine|hTen
      · have hq : exitCarry (aligned Y.tail 1 1).reverse 1=0 :=
          nine_target_bit _ (by simpa only [hNine.1,List.headD_cons] using hTarget)
        have hMap : paddedScan (aligned Y.tail 1 1) 0 1 9 4=C3++[10] := by
          simpa only [hq,hNine.1,List.tail_cons,Nat.reduceAdd,Nat.reduceMod] using hResidual
        exact Or.inl ⟨hNine.1,hq,hMap⟩
      · have hq : exitCarry (aligned Y.tail 1 1).reverse 1=1 :=
          ten_target_bit _ (by simpa only [hTen.1,List.headD_cons] using hTarget)
        have hMap : paddedScan (aligned Y.tail 1 1) 0 1 0 4=C3++[10] := by
          simpa only [hq,hTen.1,List.tail_cons,Nat.reduceAdd,Nat.reduceMod] using hResidual
        exact Or.inr ⟨hTen.1,hq,hMap⟩

#print axioms fourteen_seven_ten_forces_source_nine
end PhaseSixtyOneThirteenFourteenSevenTenSourceNine
end UniformCapLeftTailDynamics
