import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenSameWordPredecessor

/-! A complete phase12 map cannot begin2,8 on the same actual Q11 word.
The only two-cell source rows are9,13 and9,18. The latter violates the
retained state3 head bound. In the former, the exact suffix[10,13] preserves
reverse inlet1; the excess13 obstruction forces the remaining source port0.
Its aligned image then begins0,7, so the complete target begins2,7.
The entire actual Q10--Q14 parent is retained. No length3 premise is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseTenTwelveSameWordTerminalState
open PhaseTwelveFourteenSameWordTerminalState
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenTwoEightExclusion

private theorem two_eight_preimage_rows :
    (inv [2,8] [] 1 1 2).all
      (fun xs => decide (xs=[9,13] ∨ xs=[9,18]))=true := by
  decide +kernel

theorem nine_thirteen_same_tail_impossible
    (T R : List Nat) (hT : bounded T)
    (hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (9::13::T) 1 1))
    (hState : Terminal16State (13::(T++[10,13])) 3)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (9::13::T) 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (9::13::T) 1 1).reverse 0) 2=
      (2::8::R)++[4]) : False := by
  have hTailBound : exitCarry T.reverse 1≤1 :=
    N152CarrySeparation.NeutralRunInverse.exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
  have hPad : bounded (T++[10,13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hNotOne : exitCarry T.reverse 1≠1 := by
    intro hOne
    have hPadReverse : exitCarry (T++[10,13]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
        using hOne
    exact terminal16_excess_reverse_impossible (T++[10,13]) 3
      hState hPad hPadReverse
  have hTailReverse : exitCarry T.reverse 1=0 := by omega
  let N : List Nat := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hWord :
      N152CarrySeparation.NeutralRunInverse.aligned (9::13::T) 1 1=0::7::N := by
    simp only [N,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,N152CarrySeparation.NeutralRunInverse.exit_append,
      exitCarry,hTailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hN : bounded N := by
    intro x hx
    apply hG x
    rw [hWord]
    exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem 7 hx)
  have hNReverse : exitCarry N.reverse 0≤1 :=
    N152CarrySeparation.NeutralRunInverse.exit_bound N.reverse 0 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
  have hSevenReverse : exitCarry (7::N).reverse 0=0 := by
    calc
      exitCarry (7::N).reverse 0=(7+exitCarry N.reverse 0)/10 := by
        simp only [List.reverse_cons,
          N152CarrySeparation.NeutralRunInverse.exit_append,exitCarry]
      _=0 := Nat.div_eq_of_lt (by omega)
  have hAllReverse : exitCarry (0::7::N).reverse 0=0 := by
    calc
      exitCarry (0::7::N).reverse 0=
          (0+exitCarry (7::N).reverse 0)/10 := by
        simp only [List.reverse_cons,
          N152CarrySeparation.NeutralRunInverse.exit_append,exitCarry]
      _=0 := by rw [hSevenReverse]
  have hMap' : paddedScan (0::7::N) 0 0
      (2+exitCarry (0::7::N).reverse 0) 2=(2::8::R)++[4] := by
    simpa only [hWord] using hMap
  have hSecond := congrArg (fun W : List Nat => W.tail.headD 0) hMap'
  have hContradiction : (7:Nat)=8 := by
    simpa only [hAllReverse,padded_scan_cons,hSevenReverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      List.cons_append,List.tail_cons,List.headD_cons] using hSecond
  omega

theorem phase12_two_eight_terminal_impossible
    (X Y : List Nat) (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hState : Terminal16State (X++[10,13]) 6)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=Y++[4])
    (hPrefix : Y.take 2=[2,8]) : False := by
  have hTakeY : (Y.take 2).length=2 := by
    simp only [hPrefix,List.length_cons,List.length_nil,Nat.reduceAdd]
  have hnY : 2≤Y.length := by
    rw [←hTakeY]
    exact List.length_take_le' 2 Y
  have hLength := congrArg List.length hMap
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
    at hLength
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    at hLength
  have hLengthYX : Y.length=X.length := (Nat.add_right_cancel hLength).symm
  have hnX : 2≤X.length := by
    rw [←hLengthYX]
    exact hnY
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
      Y.take 2++(Y.drop 2++[4]) := by
    rw [hMap,←List.append_assoc,List.take_append_drop]
  have hMember0 := full_padded_prefix_mem X [] (Y.take 2) (Y.drop 2++[4])
    1 1 0 1 2 2 hX hG (by decide) (by decide) (by decide) hReverse
    (by rw [hTakeY]; exact hnX) ⟨X,by simp only [List.nil_append]⟩ hCut
  have hMember : X.take 2∈inv [2,8] [] 1 1 2 := by
    simpa only [hTakeY,hPrefix] using hMember0
  have hRows : X.take 2=[9,13] ∨ X.take 2=[9,18] :=
    of_decide_eq_true ((List.all_eq_true.mp two_eight_preimage_rows) (X.take 2) hMember)
  obtain ⟨R,hYword⟩ : ∃ R, Y=2::8::R := by
    refine ⟨Y.drop 2,?_⟩
    have he := (List.take_append_drop 2 Y).symm
    simpa only [hPrefix,List.cons_append,List.nil_append] using he
  rcases hRows with hThirteen | hEighteen
  · obtain ⟨T,hXword⟩ : ∃ T, X=9::13::T := by
      refine ⟨X.drop 2,?_⟩
      have he := (List.take_append_drop 2 X).symm
      simpa only [hThirteen,List.cons_append,List.nil_append] using he
    have hT : bounded T := by
      intro x hx
      apply hX x
      rw [hXword]
      exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 13 hx)
    have hState9 : Terminal16State (9::13::(T++[10,13])) 6 := by
      simpa only [hXword,List.cons_append] using hState
    have hState3 : Terminal16State (13::(T++[10,13])) 3 :=
      terminal16_normal_step (13::(T++[10,13])) 6 9 hState9 (by decide) (by decide)
    have hGword : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned (9::13::T) 1 1) := by
      simpa only [hXword] using hG
    have hFull : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (9::13::T) 1 1) 0 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (9::13::T) 1 1).reverse 0) 2=
        (2::8::R)++[4] := by
      simpa only [hXword,hYword] using hMap
    exact nine_thirteen_same_tail_impossible T R hT hGword hState3 hFull
  · obtain ⟨T,hXword⟩ : ∃ T, X=9::18::T := by
      refine ⟨X.drop 2,?_⟩
      have he := (List.take_append_drop 2 X).symm
      simpa only [hEighteen,List.cons_append,List.nil_append] using he
    have hState9 : Terminal16State (9::18::(T++[10,13])) 6 := by
      simpa only [hXword,List.cons_append] using hState
    have hState3 : Terminal16State (18::(T++[10,13])) 3 :=
      terminal16_normal_step (18::(T++[10,13])) 6 9 hState9 (by decide) (by decide)
    have hUpper := (terminal16_head_bounds (18::(T++[10,13])) 3 hState3).2
    have hImpossible : (18:Nat)≤13 := by
      simpa only [List.cons_append,List.headD_cons] using hUpper
    omega

theorem phase11_parent_excludes_phase13_two_eight
    (Q : Nat → List Nat) (B : List Nat)
    (hState : PhaseTenTwelveSameWordState Q B) :
    PhaseTenTwelveSameWordState Q B ∧ (Q 13).take 2≠[2,8] := by
  refine ⟨hState,?_⟩
  intro hPrefix
  have hData := hState
  rcases hData with
    ⟨hParent,_,hD,_,_,hReverse,hRow12,hDstate,_,_,hLength12⟩
  have hParentData := hParent
  rcases hParentData with
    ⟨_,hImage,_,_,_,_,_,hMap12,_,_,_,_,_,hLength13,_,_⟩
  have hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) := by
    simpa only [hRow12] using hImage
  have hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).reverse 0) 2=
      Q 13++[4] := by
    simpa only [hRow12,PhaseTwelvePrefix.phase12Prefix,paddedScan] using hMap12
  exact phase12_two_eight_terminal_impossible (Q 11) (Q 13)
    hD hG hReverse hDstate hMap hPrefix

theorem returning_phase13_two_eight_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ B, PhaseTenTwelveSameWordState Q B ∧ (Q 13).take 2≠[2,8] := by
  obtain ⟨B,hState⟩ := returning_phase10_phase12_same_word Q h
  exact ⟨B,phase11_parent_excludes_phase13_two_eight Q B hState⟩

#print axioms two_eight_preimage_rows
#print axioms nine_thirteen_same_tail_impossible
#print axioms phase12_two_eight_terminal_impossible
#print axioms phase11_parent_excludes_phase13_two_eight
#print axioms returning_phase13_two_eight_exclusion
end PhaseElevenThirteenTwoEightExclusion
end UniformCapLeftTailDynamics
