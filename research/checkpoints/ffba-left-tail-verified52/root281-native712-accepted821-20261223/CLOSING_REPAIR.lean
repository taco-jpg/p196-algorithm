import P196.UniformCapLeftTailDynamics.RootEightClosingZeroSameWordTerminalState
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility
import Init.Data.List.Nat.TakeDrop

/-! The complete closing and opening maps share the actual closing tail.
Their last cells force its forward carry to be one. The resulting Q1 map
has no added output border and uses the same aligned closing tail.
The original Q0++[2,8] source and Q1++[4] map are retained first.
Prefix inversion uses outer inlet1 and the explicit closing-tail length guard.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseOneThreeSameWordPredecessor ClosingZeroSameWordTerminalState
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingOpeningSameWordPredecessor

theorem small_final_zero_reverse
    (A : List Nat) (d : Nat) (hd : d≤8) :
    exitCarry (A++[d]).reverse 0=exitCarry A.reverse 0 := by
  have hq : d/10=0 := Nat.div_eq_of_lt (by omega)
  calc
    exitCarry (A++[d]).reverse 0=
        exitCarry A.reverse (exitCarry ([d] : List Nat).reverse 0) := by
      rw [List.reverse_append,exit_append]
    _ = exitCarry A.reverse 0 := by
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.add_zero,hq]

theorem padded_scan_append_small
    (A : List Nat) (i p t d : Nat)
    (hA : bounded A) (hi : i≤1) (hd : d≤8) :
    paddedScan (A++[d]) i 0 p t=paddedScan A i 0 p d++[t+d] := by
  induction A generalizing i p with
  | nil =>
    have hDiq : (d+i)/10=0 := Nat.div_eq_of_lt (by omega)
    have hDim : (d+i)%10=d+i := Nat.mod_eq_of_lt (by omega)
    have hDq : d/10=0 := Nat.div_eq_of_lt (by omega)
    have hDm : d%10=d := Nat.mod_eq_of_lt (by omega)
    simp [paddedScan,digits,exitCarry,hDiq,hDim,hDq,hDm]
  | cons a A ih =>
    have ha : a≤18 := hA a (by simp only [List.mem_cons_self])
    have hTail : bounded A := fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hiTail : (a+i)/10≤1 := by omega
    have hr := small_final_zero_reverse A d hd
    simp only [List.cons_append,padded_scan_cons,hr]
    exact congrArg (List.cons ((a+i)%10+p))
      (ih (i:=(a+i)/10) (p:=(a+exitCarry A.reverse 0)%10) hTail hiTail)

theorem closing_opening_reduction
    (A Z Y : List Nat) (c : Nat) (hA : bounded A) (hc : c≤1)
    (hZ : Z=A++[c+1])
    (hMap : paddedScan Z 1 0 (3+exitCarry Z.reverse 0) 2=Y++[4]) :
    c=1 ∧ Z=A++[2] ∧
      exitCarry Z.reverse 0=exitCarry A.reverse 0 ∧
      paddedScan A 1 0 (3+exitCarry A.reverse 0) 2=Y := by
  have hd : c+1≤8 := by omega
  rw [hZ,small_final_zero_reverse A (c+1) hd] at hMap
  rw [padded_scan_append_small A 1 (3+exitCarry A.reverse 0) 2 (c+1)
    hA (by decide) hd] at hMap
  have hLast := congrArg (fun W : List Nat => W.reverse.headD 0) hMap
  have hCell : 2+(c+1)=4 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD_cons] using hLast
  have hcOne : c=1 := by omega
  have hZTwo : Z=A++[2] := by simpa only [hcOne] using hZ
  have hReverse : exitCarry Z.reverse 0=exitCarry A.reverse 0 := by
    rw [hZTwo]
    exact small_final_zero_reverse A 2 (by decide)
  have hStrip :
      paddedScan A 1 0 (3+exitCarry A.reverse 0) 2++[4]=Y++[4] := by
    simpa only [hcOne] using hMap
  exact ⟨hcOne,hZTwo,hReverse,List.append_cancel_right hStrip⟩

private theorem carry_zero_or_one (r : Nat) (hr : r≤1) : r=0 ∨ r=1 := by
  omega

abbrev ClosingTail (Q : Nat → List Nat) : List Nat := (Q 227).tail

abbrev ClosingImage (Q : Nat → List Nat) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned (ClosingTail Q) 0 1

structure ClosingOpeningSameWordData (Q : Nat → List Nat) : Prop where
  source_bounded : bounded (ClosingTail Q)
  image_bounded : bounded (ClosingImage Q)
  source_word : Q 227=6::ClosingTail Q
  source_forward : exitCarry (ClosingTail Q) 0=1
  source_reverse : exitCarry (ClosingTail Q).reverse 1=0
  zero_word : Q 0=ClosingImage Q++[2]
  zero_reverse : exitCarry (Q 0).reverse 0=exitCarry (ClosingImage Q).reverse 0
  original_opening_map :
    paddedScan (Q 0) 1 0 (3+exitCarry (Q 0).reverse 0) 2=Q 1++[4]
  original_opening_source :
    Q 1++[4,10,16]=
      PhaseThirtyNinePrefixFilters.phase38Scan (Q 0++[2,8]) 1 (3+exitCarry (Q 0).reverse 0)
  same_one_map :
    paddedScan (ClosingImage Q) 1 0 (3+exitCarry (ClosingImage Q).reverse 0) 2=Q 1
  source_terminal : Terminal16State (ClosingTail Q++[10,13]) 1
  one_short_terminal : Terminal16State (Q 1++[10]) 4
  length_zero : (ClosingTail Q).length+1=(Q 0).length
  length_one : (ClosingTail Q).length+1=(Q 1).length

abbrev ClosingOpeningWholeState (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  (PhaseOneThreeWholeState Q B n ∧ ClosingZeroSameWordData Q) ∧
    ClosingOpeningSameWordData Q

theorem closing_opening_same_word_state
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n ∧ ClosingZeroSameWordData Q) :
    ClosingOpeningWholeState Q B n := by
  obtain ⟨M,T,hM0,hT,hSource,hMr0,hRootMap,hTerminal0,hLengthM,hRows⟩ :=
    hParent.2.source_cut
  have hMdef : ClosingTail Q=M := by
    change (Q 227).tail=M
    rw [hSource]
    rfl
  have hM : bounded (ClosingTail Q) := by simpa only [hMdef] using hM0
  have hMr : exitCarry (ClosingTail Q).reverse 1=0 := by
    simpa only [hMdef] using hMr0
  have hWord : Q 227=6::ClosingTail Q := by simpa only [hMdef] using hSource
  have hZero :
      Q 0=ClosingImage Q++[exitCarry (ClosingTail Q) 0+1] := by
    simpa only [ClosingImage,hMdef] using hRootMap
  have hImage : bounded (ClosingImage Q) := by
    intro x hx
    apply hParent.1.2.2.zero_bounded x
    rw [hZero]
    exact List.mem_append_left _ hx
  have hc : exitCarry (ClosingTail Q) 0≤1 :=
    exit_bound (ClosingTail Q) 0 (by decide) hM
  obtain ⟨hForward,hZeroTwo,hZeroReverse,hOneMap⟩ :=
    closing_opening_reduction (ClosingImage Q) (Q 0) (Q 1)
      (exitCarry (ClosingTail Q) 0) hImage hc hZero hParent.1.2.2.phase0_map
  have hTerminal : Terminal16State (ClosingTail Q++[10,13]) 1 := by
    simpa only [hMdef] using hTerminal0
  have hOneShort : Terminal16State (Q 1++[10]) 4 :=
    padded_terminal16_state (ClosingImage Q) (Q 1)
      1 0 (3+exitCarry (ClosingImage Q).reverse 0) 2 4 hImage
      (by decide) (by decide) (by decide)
      (Nat.add_right_comm 3 (exitCarry (ClosingImage Q).reverse 0) 1)
      hOneMap.symm
  have hLengthZero : (ClosingTail Q).length+1=(Q 0).length := by
    simpa only [hMdef] using hLengthM
  exact ⟨hParent,
    { source_bounded := hM
      image_bounded := hImage
      source_word := hWord
      source_forward := hForward
      source_reverse := hMr
      zero_word := hZeroTwo
      zero_reverse := hZeroReverse
      original_opening_map := hParent.1.2.2.phase0_map
      original_opening_source := hParent.1.2.2.terminal_one_exact_source
      same_one_map := hOneMap
      source_terminal := hTerminal
      one_short_terminal := hOneShort
      length_zero := hLengthZero
      length_one := hLengthZero.trans hParent.1.2.2.length_zero_one }⟩

def ClosingOneRows (ys seed : List Nat) : List EndpointRow :=
  prefixPreimagesWithPorts ys seed 0 1 0 0 3++
    prefixPreimagesWithPorts ys seed 0 1 0 1 4

theorem closing_one_annotated_predecessor
    (Q : Nat → List Nat) (B seed : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hk : k≤(ClosingTail Q).length)
    (hSeed : ∃ R, ClosingTail Q=seed++R) :
    ClosingOpeningWholeState Q B n ∧
      k≤(ClosingTail Q).length ∧ (∃ R, ClosingTail Q=seed++R) ∧
      ((ClosingTail Q).take k,exitCarry ((ClosingTail Q).drop k).reverse 1,
        exitCarry ((ClosingImage Q).drop k).reverse 0)∈
          ClosingOneRows ((Q 1).take k) seed ∧
      terminal16ExactPrefixPossible ((ClosingTail Q).take k) 1
        (exitCarry ((ClosingTail Q).drop k).reverse 1)=true ∧
      (k=(ClosingTail Q).length →
        exitCarry ((ClosingTail Q).drop k).reverse 1=1 ∧
        exitCarry ((ClosingImage Q).drop k).reverse 0=0) := by
  have h := hWhole.2
  have hkOne : k≤(Q 1).length := Nat.le_trans hk (by
    rw [←h.length_one]
    exact Nat.le_succ _)
  have hTakeLength : ((Q 1).take k).length=k := List.length_take_of_le hkOne
  have hCoverLength : ((Q 1).take k).length≤(ClosingTail Q).length := by
    simpa only [hTakeLength] using hk
  have hMap :
      paddedScan (ClosingImage Q) 1 0 (3+exitCarry (ClosingImage Q).reverse 0) 2=
        (Q 1).take k++(Q 1).drop k := by
    simpa only [List.take_append_drop] using h.same_one_map
  have hCover := prefix_preimages_with_ports_cover
    (ClosingTail Q) seed ((Q 1).take k) ((Q 1).drop k)
    0 1 1 0 (3+exitCarry (ClosingImage Q).reverse 0) 2
    h.source_bounded h.image_bounded
    (by decide) (by decide) (by decide) (by decide)
    hCoverLength hSeed hMap
  have hCoverExact :
      ((ClosingTail Q).take k,exitCarry ((ClosingTail Q).drop k).reverse 1,
        exitCarry ((ClosingImage Q).drop k).reverse 0)∈
      prefixPreimagesWithPorts ((Q 1).take k) seed 0 1 0
        (exitCarry (ClosingImage Q).reverse 0)
        (3+exitCarry (ClosingImage Q).reverse 0) := by
    simpa only [hTakeLength,h.source_reverse,ClosingImage] using hCover
  have hImageReverse : exitCarry (ClosingImage Q).reverse 0≤1 :=
    exit_bound (ClosingImage Q).reverse 0 (by decide)
      (fun x hx => h.image_bounded x (List.mem_reverse.mp hx))
  have hMember :
      ((ClosingTail Q).take k,exitCarry ((ClosingTail Q).drop k).reverse 1,
        exitCarry ((ClosingImage Q).drop k).reverse 0)∈
      ClosingOneRows ((Q 1).take k) seed := by
    rcases carry_zero_or_one (exitCarry (ClosingImage Q).reverse 0) hImageReverse with h0 | h1
    · exact List.mem_append.mpr (Or.inl (by simpa only [h0] using hCoverExact))
    · exact List.mem_append.mpr (Or.inr (by simpa only [h1] using hCoverExact))
  have hWholeBound : bounded (ClosingTail Q++[10,13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.source_bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hSplit :
      (ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13])=
        ClosingTail Q++[10,13] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hBound : bounded ((ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13])) := by
    rw [hSplit]
    exact hWholeBound
  have hState :
      Terminal16State ((ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13])) 1 := by
    rw [hSplit]
    exact h.source_terminal
  have hEndpoint :
      exitCarry ((ClosingTail Q).drop k).reverse 1=
        exitCarry ((ClosingTail Q).drop k++[10,13]).reverse 1 :=
    (terminal_ten_thirteen_reverse_one ((ClosingTail Q).drop k)).symm
  have hCheck := terminal16_exact_prefix_possible_of_state
    ((ClosingTail Q).take k) ((ClosingTail Q).drop k++[10,13]) 1
    (exitCarry ((ClosingTail Q).drop k).reverse 1) hBound hState hEndpoint
  have hFull :
      k=(ClosingTail Q).length →
        exitCarry ((ClosingTail Q).drop k).reverse 1=1 ∧
        exitCarry ((ClosingImage Q).drop k).reverse 0=0 := by
    intro hK
    simpa only [hK,ClosingImage] using
      (complete_cut_endpoint_inlets (ClosingTail Q) 0 1 0)
  exact ⟨hWhole,hk,hSeed,hMember,hCheck,hFull⟩

theorem opening_padding_take_ten
    (Z : List Nat) (hSize : 10≤(Z++[2,8]).length) :
    (Z++[2,8]).take 10=Z.take 10++([2,8] : List Nat).take (10-Z.length) ∧
      ((Z.length=8 ∧ (Z++[2,8]).take 10=Z++[2,8]) ∨
       (Z.length=9 ∧ (Z++[2,8]).take 10=Z++[2]) ∨
       (10≤Z.length ∧ (Z++[2,8]).take 10=Z.take 10)) := by
  constructor
  · exact List.take_append_eq_append_take
  · have hLength : 8≤Z.length := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hSize
      omega
    by_cases h8 : Z.length=8
    · exact Or.inl ⟨h8,by
        simpa only [h8] using (List.take_append (l₁:=Z) (l₂:=[2,8]) 2)⟩
    · by_cases h9 : Z.length=9
      · exact Or.inr (Or.inl ⟨h9,by
          simpa only [h9] using (List.take_append (l₁:=Z) (l₂:=[2,8]) 1)⟩)
      · have h10 : 10≤Z.length := by omega
        exact Or.inr (Or.inr ⟨h10,List.take_append_of_le_length h10⟩)

#print axioms UniformCapLeftTailDynamics.ClosingOpeningSameWordPredecessor.small_final_zero_reverse
#print axioms UniformCapLeftTailDynamics.ClosingOpeningSameWordPredecessor.padded_scan_append_small
#print axioms UniformCapLeftTailDynamics.ClosingOpeningSameWordPredecessor.closing_opening_reduction
#print axioms UniformCapLeftTailDynamics.ClosingOpeningSameWordPredecessor.carry_zero_or_one
#print axioms UniformCapLeftTailDynamics.ClosingOpeningSameWordPredecessor.closing_opening_same_word_state
#print axioms UniformCapLeftTailDynamics.ClosingOpeningSameWordPredecessor.closing_one_annotated_predecessor
#print axioms UniformCapLeftTailDynamics.ClosingOpeningSameWordPredecessor.opening_padding_take_ten
end ClosingOpeningSameWordPredecessor
end UniformCapLeftTailDynamics
