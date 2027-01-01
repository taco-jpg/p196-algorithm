import P196.UniformCapLeftTailDynamics.RootEightPaddedSixteenTwelveBackward
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenExcessRightAncestry

/-! The retained phase53-last15 history reaches the SAME phase49 word.
The original Returning trace supplies complete48/49/50 maps. Reflection
preserves terminal10 and the target suffix13,14,7. The phase49-last8 arm
forces the actual reversed prefix8,12,6 and target second9; no whole-arm
impossibility or additional original caller guard is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortySixFiftyComplete PaddedScanReflection
open PhaseFiftyThreeSeventeenBackwardRightBoundary
open PhaseFiftyThreeSeventeenExcessRightAncestry PaddedSixteenTwelveBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenLastFifteenBeforeFifty

structure SeventeenLastFifteenPhase49Data
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat) : Prop where
  earlier : SeventeenLast53FifteenRightData Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z
  complete46_50 : FortySixFiftyTrace Q
  reflected_word51 : (Q 51).reverse=12::z::(Z++[13,14,7])
  reverse49 : exitCarry (Q 49).reverse 0=0
  forward49 : exitCarry (Q 49) 1=0
  reflected_state49 : Terminal16State ((Q 49).reverse++[10]) 2
  full_reflected49 : (Q 50).reverse=aligned (Q 49).reverse 0 1
  full_reflected50 : paddedScan (Q 50).reverse 0 0
    (8+exitCarry (Q 50) 0) 1=16::(Q 51).reverse
  backward : SixteenTwelveBackwardData (Q 49).reverse
    (Z++[13,14,7]) z u v r s M
  tail_length : M.length=Z.length+3
  tail_minimum : 3≤M.length
  target_four_first_four : z=4 → u=4
  eight_continuation : u=8 →
    ∃ N, EightTwelveSixBackwardData (Q 49).reverse
      (Z++[13,14,7]) z u v r s M N ∧ N.length=Z.length+2

theorem phase53_last_fifteen_phase49_complete
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (h : SeventeenLast53FifteenRightData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z) :
    ∃ u v r s M, SeventeenLastFifteenPhase49Data Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M := by
  have hComplete : FortySixFiftyTrace Q :=
    (returning_phase46_fifty_complete Q h.earlier.phase51.returning).2.2.2.2
  have hSaved := hComplete
  obtain ⟨hEdges,U0,h45,hU0,hU0ne,hU0r,h45r,h46,
    hB46,hB47,hB48,hB49,hB50,hM46,h47f,h47r,hA48,hM48,
    h49f,h49r,hA50,hM50⟩ := hSaved
  have hRev49 : (Q 50).reverse=aligned (Q 49).reverse 0 1 := by
    exact (congrArg List.reverse hA50).trans (aligned_reverse_exact (Q 49) 1 0)
  have hB49r : bounded (Q 49).reverse :=
    fun y hy => hB49 y (List.mem_reverse.mp hy)
  have hB50r : bounded (aligned (Q 49).reverse 0 1) := by
    intro y hy
    apply hB50 y
    exact List.mem_reverse.mp (by rw [hRev49]; exact hy)
  have hMap48 : paddedScan (Q 48) 1 0
      (1+exitCarry (Q 48).reverse 0) 2=Q 49++[4] := hM48
  have hWholeState := padded_scan_reflected_terminal_state
    (Q 48) (Q 49++[4]) 1 0 1 2
    hB48 (by decide) (by decide) (by decide) hMap48
  have hStateFour : Terminal16State (4::((Q 49).reverse++[10])) 2 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.append_assoc,Nat.reduceAdd] using hWholeState
  have hState49 : Terminal16State ((Q 49).reverse++[10]) 2 :=
    terminal16_normal_step ((Q 49).reverse++[10]) 2 4 hStateFour
      (by decide) (by decide)
  have hMap50 : paddedScan (Q 50) 0 0
      (1+exitCarry (Q 50).reverse 0) 8=Q 51++[16] := hM50
  have hRev50 : paddedScan (Q 50).reverse 0 0
      (8+exitCarry (Q 50) 0) 1=16::(Q 51).reverse := by
    have hh := congrArg List.reverse hMap50
    rw [padded_scan_reverse_carry_shift] at hh
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append] using hh
  have hRev51 : (Q 51).reverse=12::z::(Z++[13,14,7]) := by
    have hh := congrArg List.reverse h.earlier.phase51.word51
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc,h.earlier.boundary52.reverse_word,h.last51,
      h.excess.source_word,List.cons_append] using hh
  have hForwardImage : exitCarry (Q 50) 0=
      exitCarry (aligned (Q 49).reverse 0 1).reverse 0 := by
    have hh := congrArg (fun L : List Nat => exitCarry L.reverse 0) hRev49
    simpa only [List.reverse_reverse] using hh
  have hFull : paddedScan (aligned (Q 49).reverse 0 1) 0 0
      (8+exitCarry (aligned (Q 49).reverse 0 1).reverse 0) 1=
      16::12::z::(Z++[13,14,7]) := by
    simpa only [hRev49,hForwardImage,hRev51] using hRev50
  have hSourceReverse : exitCarry ((Q 49).reverse).reverse 1=0 := by
    simpa only [List.reverse_reverse] using h49f
  obtain ⟨u,v,r,s,M,hBackward⟩ :=
    complete_sixteen_twelve_backward (Q 49).reverse (Z++[13,14,7]) z
      hB49r hB50r h49r hSourceReverse hState49 h.excess.head_cases hFull
  have hLength : M.length=Z.length+3 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd]
      using hBackward.tail_length
  have hEight : u=8 →
      ∃ N, EightTwelveSixBackwardData (Q 49).reverse
        (Z++[13,14,7]) z u v r s M N ∧ N.length=Z.length+2 := by
    intro hu8
    obtain ⟨N,hN⟩ := complete_eight_twelve_six_backward
      (Q 49).reverse (Z++[13,14,7]) z u v r s M hBackward hu8
    have hNLength := hN.length_relation
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd]
      at hNLength
    exact ⟨N,hN,by omega⟩
  have hFour : z=4 → u=4 := by
    intro hz4
    rcases hBackward.rows with h2|h6|h12
    · exact h2.1
    · exact h6.1
    · obtain ⟨N,hN,hLen⟩ := hEight h12.1
      have hz9 := hN.target_nine
      omega
  exact ⟨u,v,r,s,M,{
    earlier := h
    complete46_50 := hComplete
    reflected_word51 := hRev51
    reverse49 := h49r
    forward49 := h49f
    reflected_state49 := hState49
    full_reflected49 := hRev49
    full_reflected50 := hRev50
    backward := hBackward
    tail_length := hLength
    tail_minimum := by omega
    target_four_first_four := hFour
    eight_continuation := hEight }⟩

#print axioms phase53_last_fifteen_phase49_complete
end PhaseFiftyThreeSeventeenLastFifteenBeforeFifty
end UniformCapLeftTailDynamics
