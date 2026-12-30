import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9FourThirteenCut
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! The Q9 [4,13] residual has head0 or4 at the next actual Q11 head7.
The full excess13 marker is reduced by accepted790 only after that head
is derived; both exact following phase10 inlets are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9FourThirteenNext

def Phase10FourThirteenCases (H U : List Nat) : Prop :=
  (∃ A, H=0::A ∧ Terminal16State (A++[16,16]) 1 ∧
    AlignedPaddedState A (U++[10]) 0 1 1 1 4 0 ∧
    paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=U++[10]) ∨
  (∃ A, H=4::A ∧ Terminal16State (A++[16,16]) 5 ∧
    AlignedPaddedState A (U++[10]) 0 1 1 1 4 1 ∧
    paddedScan (aligned A 0 1) 1 1
      (exitCarry (aligned A 0 1).reverse 1) 4=U++[10])

theorem q9_four_thirteen_phase10_next
    (H U : List Nat)
    (hTerminal : Terminal16State (13::(H++[16,16])) 3)
    (hMap : AlignedPaddedState H (7::(U++[10])) 1 1 1 6 4 0) :
    Phase10FourThirteenCases H U := by
  have hNonempty : U++[10]≠[] := by
    intro hn
    have hh := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step H (U++[10]) 1 1 1 6 4 0 1
      hMap hNonempty (by decide) (by decide)
  have hCases : (x=0 ∧ s=0) ∨ (x=4 ∧ s=1) := by omega
  rcases hCases with ⟨hZero,hsZero⟩ | ⟨hFour,hsOne⟩
  · have hAMap : AlignedPaddedState A (U++[10]) 0 1 1 1 4 0 := by
      simpa only [hsZero] using hNext
    have hAState : Terminal16State (A++[16,16]) 1 :=
      terminal16_excess_low_including_zero_step (A++[16,16]) 3 0 (by decide)
        (by simpa only [hWord,hZero,List.cons_append] using hTerminal)
    have hAReverse : exitCarry A.reverse 1=0 := hAMap.source_reverse
    have hForm : aligned H 1 1=1::aligned A 0 1 := by
      simp only [hWord,hZero,aligned_cons,hAReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun z hz => hAMap.image_bounded z (List.mem_reverse.mp hz))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
    have hDiv : (1+i)/10=0 := by omega
    have hMod : (1+exitCarry (aligned A 0 1).reverse 1)%10=
        1+exitCarry (aligned A 0 1).reverse 1 := by omega
    have hExact : paddedScan (aligned A 0 1) 0 1
        (1+exitCarry (aligned A 0 1).reverse 1) 4=U++[10] := by
      have hh := congrArg List.tail hScan
      simpa only [hForm,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
    exact Or.inl ⟨A,by simpa only [hZero] using hWord,hAState,hAMap,hExact⟩
  · have hAMap : AlignedPaddedState A (U++[10]) 0 1 1 1 4 1 := by
      simpa only [hsOne] using hNext
    have hAState : Terminal16State (A++[16,16]) 5 :=
      terminal16_excess_low_including_zero_step (A++[16,16]) 3 4 (by decide)
        (by simpa only [hWord,hFour,List.cons_append] using hTerminal)
    have hAReverse : exitCarry A.reverse 1=1 := hAMap.source_reverse
    have hForm : aligned H 1 1=10::aligned A 0 1 := by
      simp only [hWord,hFour,aligned_cons,hAReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun z hz => hAMap.image_bounded z (List.mem_reverse.mp hz))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
    have hDiv : (10+i)/10=1 := by omega
    have hMod : (10+exitCarry (aligned A 0 1).reverse 1)%10=
        exitCarry (aligned A 0 1).reverse 1 := by omega
    have hExact : paddedScan (aligned A 0 1) 1 1
        (exitCarry (aligned A 0 1).reverse 1) 4=U++[10] := by
      have hh := congrArg List.tail hScan
      simpa only [hForm,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
    exact Or.inr ⟨A,by simpa only [hFour] using hWord,hAState,hAMap,hExact⟩

end B581Row107Q9FourThirteenNext
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107Q9FourThirteenNext.q9_four_thirteen_phase10_next
