import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenElevenZeroFifteenSourcePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenC16SixthCellCut

/-! Attach the complete C16 contraction to the SAME original orbit.
The original five guards, nested D7 implication, complete accepted
sixteen producer and original C15/C16 predecessor are retained.
The phase46 image remains followed by its literal final14 in Q46.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open B581Row107U9SevenPhaseFortyThreePhysical
open B581Row107U9SevenElevenZeroFifthFivePhysical
open B581Row107U9SevenElevenZeroFifteenSourcePhysical
open B581U9SevenC16SixthCellCut

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenC16SixthCellPhysical

abbrev U9SevenC16SixthCellData (Q : Nat → List Nat) : Prop :=
  let R := (Q 43).drop 5
  let P := (Q 45).drop 5
  let J := (Q 47).drop 4
  let S := (Q 49).drop 4
  let b := exitCarry P.tail.reverse 1
  bounded R ∧ bounded P ∧ bounded J ∧ bounded S ∧
    bounded (aligned R 1 0) ∧ bounded (aligned P 0 1) ∧
    bounded (aligned J 0 1) ∧ C16SixthCellData R P J S ∧
    Q 43=6::7::9::11::15::7::R.tail ∧
    Q 44=12::15::9::3::11::aligned R 1 0 ∧
    Q 45=8::9::5::13::5::8::P.tail ∧
    Q 46=(18::11::6::11::aligned P 0 1)++[14] ∧
    Q 47=16::11::8::8::(9+b)::J.tail ∧
    Q 48=14::3::17::17::aligned J 0 1 ∧
    Q 49=7::8::11::16::S ∧
    (Q 43).take 6=[6,7,9,11,15,7] ∧
    (Q 45).take 6=[8,9,5,13,5,8] ∧
    (Q 47).take 5=[16,11,8,8,9+b] ∧
    (Q 46).drop 4=aligned P 0 1++[14] ∧
    (Q 48).drop 4=aligned J 0 1

structure U9SevenC16SixthCellOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenElevenZeroFifteenSourceOriginalData Q B
  accepted : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      (Q 49).tail.tail.tail.headD 0=16 →
      U9SevenC16SixthCellData Q

theorem closing_b581_row107_u9_seven_c16_sixth_cell_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenC16SixthCellOriginalData Q B := by
  have hOld :=
    closing_b581_row107_u9_seven_eleven_zero_fifteen_source_physical
      Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      accepted := hOld.2.2.earlier.sixteen
      late := ?_ }⟩
  intro X0 hThree hEleven hZero hSixteen
  let R := (Q 43).drop 5
  let P := (Q 45).drop 5
  let J := (Q 47).drop 4
  let S := (Q 49).drop 4
  let E := (Q 44).drop 5
  have hSource := hOld.2.2.late X0 hThree hEleven hZero
  dsimp only [U9SevenElevenZeroFifteenSourceData] at hSource
  obtain ⟨hDBound,hXBound,hNBound,hKBound,hABound,hPBound,hRBound,hEBound,
    h40Word,h41Word,h42Word,h43Word,h44Word,h45Word,hKWord,hAWord,
    hNAligned,hAAligned,hEAligned,hRNe,hPNe,hXHead,hDReverse,hKReverse,
    hKForward,hRReverse,hRForward,hPForward,h40Map,h42Map,h44Map,
    h43Fifth,h44Fifth⟩ := hSource
  have hFortyThree : U9SevenPhaseFortyThreeOriginalData Q B :=
    hOld.2.2.earlier.earlier.earlier.earlier.fourth.earlier.earlier.earlier
  have hFortyThreeData := hFortyThree.late X0 hThree
  obtain ⟨h33Head,hSixTrace,h43Three,h43Take,h43TailBound,h43Length,
    h42Port,h42Reverse,h42Scan,h43State,h43TailState,h43Second,h43Third⟩ :=
      hFortyThreeData
  have h43Drop : (Q 43).drop 3=11::15::R := by
    have hh := congrArg (fun V : List Nat => V.drop 3) h43Word
    simpa only [List.drop] using hh
  have hStateAtThree : Terminal16State (11::15::(R++[4,10])) 3 := by
    simpa only [h43Drop,List.cons_append] using h43TailState
  have hAfterEleven : Terminal16State (15::(R++[4,10])) 8 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (15::(R++[4,10])) 3 11 hStateAtThree
        (by decide) (by decide)
  have hRState : Terminal16State (R++[4,10]) 7 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (R++[4,10]) 8 15 hAfterEleven
        (by decide) (by decide)
  have hAccepted := hOld.2.2.earlier.sixteen X0 hThree hEleven hZero hSixteen
  have hRemaining : SixteenRemainingTrace Q := hAccepted.1.2
  obtain ⟨o,t,a,b,V,C,J0,F,S0,h45Old,h46Old,h47Old,h48Old,h49Old,
    hVBound,hCBound,hJBound,hFBound,hSBound,hVNe,hCNe,hJNe,hFNe,hSNe,
    hDeep,hCAligned,hVForward,h46Map,hFAligned,hJForward,hJReverse,
    h48Map,hSForward,hSReverse,hSLower,hSUpper⟩ := hRemaining
  have h45Equal :
      8::9::5::o::t::V=8::9::5::13::5::P := h45Old.symm.trans h45Word
  have h45TailEqual : o::t::V=13::5::P :=
    (List.cons.inj (List.cons.inj (List.cons.inj h45Equal).2).2).2
  have ho : o=13 := (List.cons.inj h45TailEqual).1
  have ht : t=5 := (List.cons.inj (List.cons.inj h45TailEqual).2).1
  have hVSame : V=P := (List.cons.inj (List.cons.inj h45TailEqual).2).2
  subst o
  subst t
  subst V
  have hSelected : exitCarry P.reverse 1=0 ∧ b=11 ∧ a=6 := by
    rcases hDeep with h0 | h5 | h10 | h15
    · exact False.elim ((show (5:Nat)≠0 by decide) h0.2.1)
    · exact ⟨h5.2.2.1,h5.2.2.2.1,h5.2.2.2.2⟩
    · exact False.elim ((show (13:Nat)≠17 by decide) h10.1)
    · exact False.elim ((show (13:Nat)≠17 by decide) h15.1)
  have hPReverse := hSelected.1
  have hb := hSelected.2.1
  have ha := hSelected.2.2
  subst b
  subst a
  have hCSame : C=aligned P 0 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hCAligned
  have hJSame : J0=J := by
    have hh := congrArg (fun V : List Nat => V.drop 4) h47Old
    simpa only [List.drop] using hh.symm
  have hSSame : S0=S := by
    have hh := congrArg (fun V : List Nat => V.drop 4) h49Old
    simpa only [List.drop] using hh.symm
  subst C
  subst J0
  subst S0
  subst F
  have hERBound : bounded (aligned R 1 0) := by
    simpa only [hEAligned] using hEBound
  have hEPort : exitCarry E.reverse 0≤1 :=
    exit_bound E.reverse 0 (by decide)
      (fun x hx => hEBound x (List.mem_reverse.mp hx))
  have hEPad : (11+exitCarry E.reverse 0)%10=1+exitCarry E.reverse 0 := by
    omega
  have h44Full : paddedScan (11::E) 0 0
      (3+exitCarry (11::E).reverse 0) 8=(5::P)++[16] := by
    simpa only [thirteenPhase44Tail,paddedScan] using h44Map
  have h44Tail : paddedScan (aligned R 1 0) 1 0
      (1+exitCarry (aligned R 1 0).reverse 0) 8=P++[16] := by
    have hh := congrArg List.tail h44Full
    simp only [padded_scan_cons,List.cons_append,List.tail_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceDiv,hEPad,hEAligned] using hh
  have hCReverse : exitCarry (aligned P 0 1).reverse 1≤1 :=
    exit_bound (aligned P 0 1).reverse 1 (by decide)
      (fun x hx => hCBound x (List.mem_reverse.mp hx))
  have hCPad :
      (11+exitCarry (aligned P 0 1).reverse 1)%10=
        1+exitCarry (aligned P 0 1).reverse 1 := by omega
  have h46Full : paddedScan (aligned P 0 1) 1 1
      (1+exitCarry (aligned P 0 1).reverse 1) 4=J := by
    simpa only [sixteenInnerPhase46,paddedScan,Nat.reduceDiv,hCPad]
      using h46Map.symm
  have h48Full : paddedScan (aligned J 0 1) 1 0
      (7+exitCarry (aligned J 0 1).reverse 0) 2=S++[4] := by
    simpa only [sixteenInnerPhase48,paddedScan] using h48Map
  have hRaw := phase44_phase46_phase48_c16_sixth_cell_cut R P J S
    hRBound hPBound hJBound hSBound hERBound hCBound hFBound hRState
    hRReverse hRForward hPReverse hPForward hJReverse hJForward
    hSReverse hSForward hSUpper h44Tail h46Full h48Full
  have h43Six : Q 43=6::7::9::11::15::7::R.tail :=
    h43Word.trans
      (congrArg (fun A : List Nat => 6::7::9::11::15::A) hRaw.source_seven)
  have h44Image : Q 44=12::15::9::3::11::aligned R 1 0 :=
    h44Word.trans
      (congrArg (fun A : List Nat => 12::15::9::3::11::A) hEAligned)
  have h45Six : Q 45=8::9::5::13::5::8::P.tail :=
    h45Word.trans
      (congrArg (fun A : List Nat => 8::9::5::13::5::A) hRaw.phase45_eight)
  have h47Five :
      Q 47=16::11::8::8::(9+exitCarry P.tail.reverse 1)::J.tail :=
    h47Old.trans
      (congrArg (fun A : List Nat => 16::11::8::8::A) hRaw.phase47_head)
  have hTake43 : (Q 43).take 6=[6,7,9,11,15,7] := by
    have hh := congrArg (fun A : List Nat => A.take 6) h43Six
    simpa only [List.take] using hh
  have hTake45 : (Q 45).take 6=[8,9,5,13,5,8] := by
    have hh := congrArg (fun A : List Nat => A.take 6) h45Six
    simpa only [List.take] using hh
  have hTake47 : (Q 47).take 5=[16,11,8,8,9+exitCarry P.tail.reverse 1] := by
    have hh := congrArg (fun A : List Nat => A.take 5) h47Five
    simpa only [List.take] using hh
  have hDrop46 : (Q 46).drop 4=aligned P 0 1++[14] := by
    have hh := congrArg (fun A : List Nat => A.drop 4) h46Old
    simpa only [List.cons_append,List.drop] using hh
  have hDrop48 : (Q 48).drop 4=aligned J 0 1 := by
    have hh := congrArg (fun A : List Nat => A.drop 4) h48Old
    simpa only [List.drop] using hh
  exact ⟨hRBound,hPBound,hJBound,hSBound,hERBound,hCBound,hFBound,hRaw,
    h43Six,h44Image,h45Six,h46Old,h47Five,h48Old,h49Old,hTake43,hTake45,
    hTake47,hDrop46,hDrop48⟩

#print axioms closing_b581_row107_u9_seven_c16_sixth_cell_physical
end B581Row107U9SevenC16SixthCellPhysical
end UniformCapLeftTailDynamics
