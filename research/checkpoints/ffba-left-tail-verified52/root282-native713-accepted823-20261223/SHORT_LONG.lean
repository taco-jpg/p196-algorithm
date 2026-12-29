import P196.UniformCapLeftTailDynamics.RootEightClosingTailNineAnnotatedPrefix

/-! A complete length-ten Q1 prefix gives an exhaustive same-source split.
The short branch is the whole length-nine closing source with its exact
ten-cell image map. The long branch keeps the annotated ten-prefix cover.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTailShortLongCover

abbrev ClosingCanonicalHeadRows (Q : Nat → List Nat) : Prop :=
  ∃ T, bounded T ∧
    (((Q 0).headD 0=8 ∧ ClosingTail Q=4::T ∧ exitCarry T.reverse 1=0 ∧
        Terminal16State (T++[10,13]) 3) ∨
     ((Q 0).headD 0=17 ∧ ClosingTail Q=8::T ∧ exitCarry T.reverse 1=1 ∧
        Terminal16State (T++[10,13]) 7) ∨
     ((Q 0).headD 0=18 ∧ ClosingTail Q=9::T ∧ exitCarry T.reverse 1=0 ∧
        Terminal16State (T++[10,13]) 8))

structure ClosingNineWholeMap (Q : Nat → List Nat) (Y : List Nat) : Prop where
  source_length : (ClosingTail Q).length=9
  image_length : (ClosingImage Q).length=9
  source_bounded : bounded (ClosingTail Q)
  image_bounded : bounded (ClosingImage Q)
  source_is_prefix : ClosingTail Q=(ClosingTail Q).take 9
  source_drop_empty : (ClosingTail Q).drop 9=[]
  image_drop_empty : (ClosingImage Q).drop 9=[]
  exact_endpoint : ClosingTailEndpoint Q 9=(ClosingTail Q,1,0)
  filtered_whole_source :
    (ClosingTail Q,1,0)∈ClosingTerminalRows (Y.take 9) []
  target_whole_word : Q 1=Y
  complete_map :
    paddedScan (ClosingImage Q) 1 0 (3+exitCarry (ClosingImage Q).reverse 0) 2=Y
  source_forward : exitCarry (ClosingTail Q) 0=1
  source_reverse : exitCarry (ClosingTail Q).reverse 1=0
  source_terminal : Terminal16State (ClosingTail Q++[10,13]) 1
  head_rows : ClosingCanonicalHeadRows Q

theorem closing_tail_actual_head_rows
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧ ClosingCanonicalHeadRows Q := by
  obtain ⟨M,T,hM,hT,hSource,hMr,hRootMap,hTerminal,hLength,hRows⟩ :=
    hWhole.1.2.source_cut
  have hCanonical : ClosingTail Q=M := by
    change (Q 227).tail=M
    simpa only [hSource,List.tail_cons]
  refine ⟨hWhole,T,hT,?_⟩
  simpa only [hCanonical] using hRows

theorem closing_tail_nine_or_ten_cover
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q [] 9 ∧
      exitCarry (ClosingTail Q) 0=1 ∧
      exitCarry (ClosingTail Q).reverse 1=0 ∧
      ClosingCanonicalHeadRows Q ∧
      (ClosingNineWholeMap Q Y ∨
        (10≤(ClosingTail Q).length ∧ ClosingFilteredCut Q [] 10 ∧
          Q 1=Y++(Q 1).drop 10 ∧
          ClosingTailEndpoint Q 10∈ClosingTerminalRows Y [])) := by
  obtain ⟨hParent,hNine,hTargetBound,hTargetSplit,hTargetNine,hNineMember⟩ :=
    closing_tail_nine_from_one_take_ten Q B Y n hWhole hY hTake
  have hAtLeastNine := hNine.source_size
  have hHeads := (closing_tail_actual_head_rows Q B n hWhole).2
  refine ⟨hParent,hNine,hWhole.2.source_forward,hWhole.2.source_reverse,hHeads,?_⟩
  by_cases hShort : (ClosingTail Q).length=9
  · have hImageLength : (ClosingImage Q).length=9 :=
      (aligned_length (ClosingTail Q) 0 1).trans hShort
    have hSourceTake : (ClosingTail Q).take 9=ClosingTail Q :=
      List.take_of_length_le (by omega)
    have hSourceDrop : (ClosingTail Q).drop 9=[] := by
      simpa only [hShort] using (List.drop_length (l:=ClosingTail Q))
    have hImageDrop : (ClosingImage Q).drop 9=[] := by
      simpa only [hImageLength] using (List.drop_length (l:=ClosingImage Q))
    have hEndpoint : ClosingTailEndpoint Q 9=(ClosingTail Q,1,0) := by
      simp only [ClosingTailEndpoint,hSourceTake,hSourceDrop,hImageDrop,
        List.reverse_nil,exitCarry]
    have hWholeMember :
        (ClosingTail Q,1,0)∈ClosingTerminalRows (Y.take 9) [] := by
      simpa only [hEndpoint] using hNineMember
    have hTargetLength : (Q 1).length=10 := by
      have hLength := hWhole.2.length_one
      omega
    have hTakeAll : (Q 1).take 10=Q 1 :=
      List.take_of_length_le (by omega)
    have hTargetWhole : Q 1=Y := hTakeAll.symm.trans hTake
    exact Or.inl
      { source_length := hShort
        image_length := hImageLength
        source_bounded := hWhole.2.source_bounded
        image_bounded := hWhole.2.image_bounded
        source_is_prefix := hSourceTake.symm
        source_drop_empty := hSourceDrop
        image_drop_empty := hImageDrop
        exact_endpoint := hEndpoint
        filtered_whole_source := hWholeMember
        target_whole_word := hTargetWhole
        complete_map := hWhole.2.same_one_map.trans hTargetWhole
        source_forward := hWhole.2.source_forward
        source_reverse := hWhole.2.source_reverse
        source_terminal := hWhole.2.source_terminal
        head_rows := hHeads }
  · have hLong : 10≤(ClosingTail Q).length := by omega
    obtain ⟨_,hTen⟩ := closing_tail_filtered_cut Q B [] n 10 hWhole
      hLong ⟨ClosingTail Q,rfl⟩
    have hTenMember : ClosingTailEndpoint Q 10∈ClosingTerminalRows Y [] := by
      simpa only [hTake] using hTen.filtered_member
    exact Or.inr ⟨hLong,hTen,hTargetSplit,hTenMember⟩

#print axioms UniformCapLeftTailDynamics.ClosingTailShortLongCover.closing_tail_actual_head_rows
#print axioms UniformCapLeftTailDynamics.ClosingTailShortLongCover.closing_tail_nine_or_ten_cover
end ClosingTailShortLongCover
end UniformCapLeftTailDynamics
