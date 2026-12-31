import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHighFourteenLatePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHighFifteenElevenFollowingZero
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveElevenTwelveFollowing

/-! SAME-original high14 attachment of the existing complete phase50/52 supplier.
The original D remaining producer supplies Leading; no source-ten premise is used.
Both complete earlier records, all44 following fields, and the new phase48
positive-following/zero-following coupling remain available.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenEightLeadingSources
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581Row107U9SevenDHighFourteenLatePhysical
open B581DHighFifteenElevenFollowingZero
open B581U9SevenTwelveElevenTwelveFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHighFourteenFollowingPhysical

abbrev ZeroFollowingHeads (Q : Nat → List Nat) : Prop :=
  ((Q 50).drop 3).headD 0=3 ∧
  ((Q 51).drop 3).headD 0=8 ∧
  exitCarry ((Q 51).drop 3).reverse 1=0 ∧
  ((Q 52).drop 2).headD 0=7 ∧
  ((Q 53).drop 2).headD 0=17 ∧
  exitCarry ((Q 49).drop 3).tail.tail 0=0

abbrev OneFollowingHeads (Q : Nat → List Nat) : Prop :=
  ((Q 50).drop 3).headD 0=6 ∧
  ((Q 51).drop 3).headD 0=11 ∧
  exitCarry ((Q 51).drop 3).reverse 1=1 ∧
  ((Q 52).drop 2).headD 0=8 ∧
  ((Q 53).drop 2).headD 0=18 ∧
  exitCarry ((Q 49).drop 3).tail.tail 1=0

structure U9SevenDHighFourteenFollowingCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHighFourteenLateCutData Q
  leading : SevenEightLeadingTrace Q
  following : TwelveElevenTwelveTrace Q
  zero_heads : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=0 →
    ZeroFollowingHeads Q
  one_heads : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=1 →
    OneFollowingHeads Q
  zero_strengthening : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=0 →
    exitCarry ((Q 47).drop 3).tail.tail.reverse 1=1 →
      PositiveFollowingZeroData Q

structure U9SevenDHighFourteenFollowingOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHighFourteenLateOriginalData Q B
  original_d : U9SevenFourthElevenZeroOneOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 35).drop 6).tail.headD 0=14 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=1 →
      U9SevenDHighFourteenFollowingCutData Q

theorem closing_b581_row107_u9_seven_d_high_fourteen_following_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHighFourteenFollowingOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_high_fourteen_late_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hOriginal := closing_b581_row107_u9_seven_fourth_eleven_zero_one_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2, original_d := hOriginal.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hFourteen hFollowing
  have hPrior := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
    hFourteen hFollowing
  have hD := hPrior.earlier.original_d
  have hRemaining := hOriginal.2.2.earlier.earlier.remaining X hThree
  have hLeading : SevenEightLeadingTrace Q := hRemaining.1.1.1.2.1
  let N := (Q 49).drop 3
  let K := ((Q 47).drop 3).tail.tail
  let H := N.tail.tail
  have hNNonempty : N≠[] := hD.target49_nonempty
  obtain ⟨n49,R49,hNWord⟩ := List.exists_cons_of_ne_nil hNNonempty
  have hFull49 : Q 49=7::8::12::n49::R49 := by
    have hh := hD.word49
    change Q 49=[7,8,12]++N at hh
    simpa only [hNWord,List.cons_append,List.nil_append] using hh
  have hCanonicalSource : (Q 49).drop 4=N.tail := by
    have hDrop : (Q 49).drop 4=R49 := by
      simpa only [List.drop_succ_cons,List.drop_zero] using
        congrArg (fun A : List Nat => A.drop 4) hFull49
    have hTail : N.tail=R49 := by
      simpa only [List.tail_cons] using congrArg List.tail hNWord
    exact hDrop.trans hTail.symm
  have hThird : (Q 49).tail.tail.headD 0=12 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun A : List Nat => A.tail.tail.headD 0) hFull49
  have hFourthWord : (Q 49).tail.tail.tail=N := by
    have hh := congrArg (fun A : List Nat => A.tail.tail.tail) hD.word49
    simpa only [List.cons_append,List.nil_append,List.tail_cons] using hh
  have hNBounds : 11≤N.headD 0 ∧ N.headD 0≤12 := by
    rcases hPrior.correlated with hZero | hOne
    · have hHead : N.headD 0=11 := by
        simpa only [List.headD_cons] using
          congrArg (fun A : List Nat => A.headD 0) hZero.2.word49
      constructor <;> omega
    · have hHead : N.headD 0=12 := by
        simpa only [List.headD_cons] using
          congrArg (fun A : List Nat => A.headD 0) hOne.2.word49
      constructor <;> omega
  have hTrace := seven_eight_twelve_eleven_twelve_following Q hLeading hThird
    (by simpa only [hFourthWord] using hNBounds.1)
    (by simpa only [hFourthWord] using hNBounds.2)
  obtain ⟨k,b,c,d,a,z,S49,G50,A51,J52,C53,hCut⟩ := hTrace.2
  have hSourceTail : S49=N.tail := hCut.canonical_source.trans hCanonicalSource
  have hSourcePort : c=exitCarry N.tail.reverse 0 :=
    hCut.source_bit_actual.trans
      (congrArg (fun A : List Nat => exitCarry A.reverse 0) hSourceTail)
  have hSourceForward : exitCarry N.tail 1=0 := by
    have hh := hCut.source_forward
    rw [hSourceTail] at hh
    exact hh
  have hTargetPort : z=exitCarry ((Q 51).drop 3).reverse 1 :=
    hCut.target_bit_actual.trans
      (congrArg (fun A : List Nat => exitCarry A.reverse 1) hCut.canonical_target)
  have hZeroHeads : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=0 →
      ZeroFollowingHeads Q := by
    intro hZero
    have hLate := (hPrior.zero_complete hZero).2
    have hNHead : N.headD 0=11 := by
      simpa only [List.headD_cons] using
        congrArg (fun A : List Nat => A.headD 0) hLate.word49
    have hk : k=11 := hCut.source_cell.trans hNHead
    have hc : c=0 := hSourcePort.trans hLate.tail49_reverse
    have hb : b=3 := by
      have hh := hCut.image_relation
      rw [hk,hc] at hh
      omega
    have ha : a=8 := by
      have hh := hCut.target_relation
      rw [hb] at hh
      omega
    have hz : z=0 := by
      rcases hCut.head_cases with hEleven | hTwelve
      · exact hEleven.2.2.1.mpr (Or.inl hc)
      · have hBad : (11 : Nat)=12 := hk.symm.trans hTwelve.1
        omega
    have h52 : ((Q 52).drop 2).headD 0=7 := by
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero,List.headD_cons,hz,Nat.add_zero] using
        congrArg (fun A : List Nat => (A.drop 2).headD 0) hCut.word52
    have h53 : ((Q 53).drop 2).headD 0=17 := by
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero,List.headD_cons,hz,Nat.add_zero] using
        congrArg (fun A : List Nat => (A.drop 2).headD 0) hCut.word53
    have hKBit : exitCarry K.reverse 1≤1 := hLate.following47_bit
    have hTailWord : N.tail=(3+exitCarry K.reverse 1)::H := by
      simpa only [List.tail_cons] using congrArg List.tail hLate.word49
    have hLow : (3+exitCarry K.reverse 1+1)/10=0 := by omega
    have hHForward : exitCarry H 0=0 := by
      have hh := hSourceForward
      rw [hTailWord] at hh
      change exitCarry H ((3+exitCarry K.reverse 1+1)/10)=0 at hh
      simpa only [hLow] using hh
    exact ⟨hCut.image_cell.symm.trans hb,hCut.target_cell.symm.trans ha,
      hTargetPort.symm.trans hz,h52,h53,hHForward⟩
  have hOneHeads : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=1 →
      OneFollowingHeads Q := by
    intro hOne
    have hLate := (hPrior.one_complete hOne).2
    have hNHead : N.headD 0=12 := by
      simpa only [List.headD_cons] using
        congrArg (fun A : List Nat => A.headD 0) hLate.word49
    have hk : k=12 := hCut.source_cell.trans hNHead
    have hc : c=1 := hSourcePort.trans hLate.tail49_reverse
    have hb : b=6 := by
      have hh := hCut.image_relation
      rw [hk,hc] at hh
      omega
    have ha : a=11 := by
      have hh := hCut.target_relation
      rw [hb] at hh
      omega
    have hz : z=1 := by
      rcases hCut.head_cases with hEleven | hTwelve
      · have hBad : (12 : Nat)=11 := hk.symm.trans hEleven.1
        omega
      · exact hTwelve.2.2
    have h52 : ((Q 52).drop 2).headD 0=8 := by
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero,List.headD_cons,hz,Nat.reduceAdd] using
        congrArg (fun A : List Nat => (A.drop 2).headD 0) hCut.word52
    have h53 : ((Q 53).drop 2).headD 0=18 := by
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero,List.headD_cons,hz,Nat.reduceAdd] using
        congrArg (fun A : List Nat => (A.drop 2).headD 0) hCut.word53
    have hKBit : exitCarry K.reverse 1≤1 := hLate.following47_bit
    have hTailWord : N.tail=(10+exitCarry K.reverse 1)::H := by
      simpa only [List.tail_cons] using congrArg List.tail hLate.word49
    have hLow : (10+exitCarry K.reverse 1+1)/10=1 := by omega
    have hHForward : exitCarry H 1=0 := by
      have hh := hSourceForward
      rw [hTailWord] at hh
      change exitCarry H ((10+exitCarry K.reverse 1+1)/10)=0 at hh
      simpa only [hLow] using hh
    exact ⟨hCut.image_cell.symm.trans hb,hCut.target_cell.symm.trans ha,
      hTargetPort.symm.trans hz,h52,h53,hHForward⟩
  exact {
    earlier := hPrior
    leading := hLeading
    following := ⟨k,b,c,d,a,z,S49,G50,A51,J52,C53,hCut⟩
    zero_heads := hZeroHeads
    one_heads := hOneHeads
    zero_strengthening := by
      intro hZero hPositive
      exact phase47_following_positive_forces_phase49_following_zero
        Q (hPrior.zero_complete hZero).2 hPositive }

end B581Row107U9SevenDHighFourteenFollowingPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHighFourteenFollowingPhysical.closing_b581_row107_u9_seven_d_high_fourteen_following_physical
