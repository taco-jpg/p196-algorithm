import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Three literal source prefixes forced by the remaining common phase6
case. The terminal13 excess marker is never replaced by an invented
state, and the terminal7 deficit is not peeled. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixThreeTwoSevenShapes

def PhaseSixThreeTwoSevenShapes (X : List Nat) : Prop :=
  (∃ T, X=10::13::0::T) ∨
  (∃ T, X=10::13::4::T) ∨
  (∃ T, X=15::7::T)

theorem phase6_terminal_seven_seven_eight_eight
    (X Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State (X++[10,13]) 7)
    (hMap : AlignedPaddedState X (7::8::8::Z) 0 1 0 6 2 1) :
    PhaseSixThreeTwoSevenShapes X := by
  obtain ⟨x,D,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (8::8::Z) 0 1 0 6 2 1 1
      hMap (by simp) (by decide) (by decide)
  have hCases : (x=10 ∧ s=1) ∨ (x=15 ∧ s=0) := by omega
  unfold PhaseSixThreeTwoSevenShapes
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
  · have hDState : Terminal16State (D++[10,13]) 3 :=
      terminal16_normal_step (D++[10,13]) 7 10
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hDMap : AlignedPaddedState D (8::8::Z) 1 1 0 1 2 1 := by
      simpa only [hS] using hAfter
    obtain ⟨y,E,t,j,hDword,hy,ht,hj,hDcell,hNext⟩ :=
      aligned_padded_normal_step D (8::Z) 1 1 0 1 2 1 7
        hDMap (by simp) (by decide) (by decide)
    have hUpper : y≤13 := by
      have h := (terminal16_head_bounds (D++[10,13]) 3 hDState).2
      simpa only [hDword,List.cons_append,List.headD_cons,Nat.reduceAdd] using h
    have hY : y=13 := by omega
    have hT : t=0 := by omega
    have hEMap : AlignedPaddedState E (8::Z) 1 1 0 7 2 0 := by
      simpa only [hT] using hNext
    obtain ⟨z,T,u,v,hEword,hz,hu,hv,hEcell,hLast⟩ :=
      aligned_padded_normal_step E Z 1 1 0 7 2 0 1
        hEMap hZ (by decide) (by decide)
    have hLastCases : z=0 ∨ z=4 := by omega
    rcases hLastCases with hZero | hFour
    · exact Or.inl ⟨T,by simpa only [hX,hDword,hY,hEword,hZero] using hWord⟩
    · exact Or.inr (Or.inl ⟨T,by
        simpa only [hX,hDword,hY,hEword,hFour] using hWord⟩)
  · have hDState : Terminal16State (D++[10,13]) 8 :=
      terminal16_normal_step (D++[10,13]) 7 15
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hDMap : AlignedPaddedState D (8::8::Z) 1 1 0 1 2 0 := by
      simpa only [hS] using hAfter
    obtain ⟨y,T,t,j,hDword,hy,ht,hj,hDcell,hNext⟩ :=
      aligned_padded_normal_step D (8::Z) 1 1 0 1 2 0 7
        hDMap (by simp) (by decide) (by decide)
    have hLower : 8≤y+1 := by
      have h := (terminal16_head_bounds (D++[10,13]) 8 hDState).1
      simpa only [hDword,List.cons_append,List.headD_cons] using h
    have hY : y=7 := by omega
    exact Or.inr (Or.inr ⟨T,by simpa only [hX,hDword,hY] using hWord⟩)

#print axioms phase6_terminal_seven_seven_eight_eight
end B581PhaseSixThreeTwoSevenShapes
end UniformCapLeftTailDynamics
