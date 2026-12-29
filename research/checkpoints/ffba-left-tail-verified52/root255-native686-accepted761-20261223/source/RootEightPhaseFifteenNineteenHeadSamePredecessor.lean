import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Generic SAME-B phase16/18 predecessor for actual Q19 head13.
The full phase15 head trace is retained. No Q23 head, Q29 prefix,
returning-cap premise, or independently selected B is introduced.
Extracted literally from the previously saved head7 predecessor body.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseFifteenNineteenHead
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFifteenNineteenHeadSamePredecessor

theorem phase15_head13_same_phase16_phase18_sources
    (Q : Nat → List Nat) (B : List Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (h19 : (Q 19).headD 0=13) :
    PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        PhaseSixteenEighteenTrace Q B ∧
        PhaseEighteenTwentyTrace Q (Q 18) ∧
        bounded B ∧ B≠[] ∧ Q 15=11::B ∧
        exitCarry B 1=1 ∧ exitCarry B.reverse 1=1 ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) ∧
        Q 16=N152CarrySeparation.NeutralRunInverse.aligned B 1 1++[14] ∧
        Q 17=phase16Prefix
          (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) ∧
        bounded (Q 17) ∧ bounded (Q 18) ∧ Q 17≠[] ∧
        Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 ∧
        exitCarry (Q 17) 1=1 ∧ exitCarry (Q 17).reverse 1=0 ∧
        exitCarry (Q 17).tail.reverse 1=0 ∧
        ((Q 17).headD 0=4 ∨ (Q 17).headD 0=9) ∧
        (((Q 17).headD 0=4 ∧ B.headD 0=10 ∧ exitCarry B.tail.reverse 1=0) ∨
         ((Q 17).headD 0=4 ∧ B.headD 0=14 ∧ exitCarry B.tail.reverse 1=1) ∨
         ((Q 17).headD 0=9 ∧ B.headD 0=12 ∧ exitCarry B.tail.reverse 1=1)) ∧
        (Q 17).getLastD 0=10 ∧ exitCarry (Q 17).dropLast 1=1 ∧
        (paddedScan (Q 18) 0 0
          (3+exitCarry (Q 18).reverse 0) 2=Q 19++[4]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) 0 0
          (3+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1).reverse 0) 2=
          Q 19++[4]) := by
  have hSixteen : PhaseSixteenEighteenTrace Q B := hTrace.2.1
  have hSixteenData := hSixteen
  rcases hSixteenData with
    ⟨hB,hBne,h15,hBf,hBr,hD,h16,h17,hE,h18,hEf,hEr,hElast,hEdr,_⟩
  have h17bound : bounded (Q 17) := by
    simpa only [h17] using hE
  have h18word :
      Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
    simpa only [h17] using h18
  have h17forward : exitCarry (Q 17) 1=1 := by
    simpa only [h17] using hEf
  have h17reverse : exitCarry (Q 17).reverse 1=0 := by
    simpa only [h17] using hEr
  have h17last : (Q 17).getLastD 0=10 := by
    simpa only [h17] using hElast
  have h17drop : exitCarry (Q 17).dropLast 1=1 := by
    simpa only [h17] using hEdr
  have h17ne : Q 17≠[] := by
    intro hz
    have hBad : (1 : Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using h17reverse
    exact False.elim ((by decide : (1 : Nat)≠0) hBad)
  have hHeads := hTrace.2.2.2.1
  have hRows :
      (((Q 17).headD 0=4 ∧ B.headD 0=10 ∧ exitCarry B.tail.reverse 1=0) ∨
       ((Q 17).headD 0=4 ∧ B.headD 0=14 ∧ exitCarry B.tail.reverse 1=1) ∨
       ((Q 17).headD 0=9 ∧ B.headD 0=12 ∧ exitCarry B.tail.reverse 1=1)) ∧
        exitCarry (Q 17).tail.reverse 1=0 := by
    simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hHeads
    rcases hHeads with
      ⟨hBad,_,_,_,_⟩|⟨hBad,_,_,_,_⟩|
      ⟨_,h4,h0,h10,hb0⟩|⟨_,h4,h0,h14,hb1⟩|⟨_,h9,h0,h12,hb1⟩
    · exact False.elim ((by decide : (13 : Nat)≠11) (h19.symm.trans hBad))
    · exact False.elim ((by decide : (13 : Nat)≠11) (h19.symm.trans hBad))
    · exact ⟨Or.inl ⟨h4,h10,hb0⟩,h0⟩
    · exact ⟨Or.inr (Or.inl ⟨h4,h14,hb1⟩),h0⟩
    · exact ⟨Or.inr (Or.inr ⟨h9,h12,hb1⟩),h0⟩
  have h17heads : (Q 17).headD 0=4 ∨ (Q 17).headD 0=9 := by
    rcases hRows.1 with ⟨h4,_,_⟩|⟨h4,_,_⟩|⟨h9,_,_⟩
    · exact Or.inl h4
    · exact Or.inl h4
    · exact Or.inr h9
  have hEighteen : PhaseEighteenTwentyTrace Q (Q 18) := by
    simpa only [←h18] using hTrace.2.2.1.1
  have h18bound : bounded (Q 18) := hEighteen.1
  have hMap18 := hEighteen.2.2.2.2.1
  have h18raw : paddedScan (Q 18) 0 0
      (3+exitCarry (Q 18).reverse 0) 2=Q 19++[4] := by
    simpa only [phase18Prefix,paddedScan] using hMap18
  have h18aligned : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) 0 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1).reverse 0) 2=
      Q 19++[4] := by
    simpa only [h18word] using h18raw
  exact ⟨hTrace,hSixteen,hEighteen,hB,hBne,h15,hBf,hBr,hD,
    h16,h17,h17bound,h18bound,h17ne,h18word,h17forward,h17reverse,hRows.2,
    h17heads,hRows.1,h17last,h17drop,h18raw,h18aligned⟩

#print axioms phase15_head13_same_phase16_phase18_sources
end PhaseFifteenNineteenHeadSamePredecessor
end UniformCapLeftTailDynamics
