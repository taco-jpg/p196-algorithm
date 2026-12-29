import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTwoFortyNineSevenOneThreeCellActual

/-! The actual terminal16 branch cannot have the minimal three-cell
suffix. The entire previous physical result remains as its first
conjunct. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveTerminalSources
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
open PhaseFortyThreeFortyFiveSevenOneLength
open PhaseFortyOneFortyThreeSevenOneTerminalSources
open PhaseFortyTwoFortyNineSevenOneThreeCellRows
open PhaseFortyTwoFortyNineSevenOneThreeCellActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFortyFiveSevenOneTerminalSixteenLength

private theorem terminal_three_ne_sixteen
    (n : Nat) (h : n=12 ∨ n=9 ∨ n=14) : n≠16 := by
  omega

private theorem length_strict_after_nine
    (n : Nat) (hn : 9≤n) (hne : n≠9) : 10≤n := by
  omega

theorem seven_one_three_cell_terminal_endpoints
    (Q : Nat → List Nat)
    (hRows : ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49]) :
    (Q 45).getLastD 0=12 ∨ (Q 45).getLastD 0=9 ∨
      (Q 45).getLastD 0=14 := by
  rcases hRows with hA | hB | hC
  · have h45 := congrArg (fun L : List (List Nat) => L.tail.tail.headD []) hA
    change Q 45=[8,9,5,13,4,2,6,9,12] at h45
    exact Or.inl (by rw [h45]; rfl)
  · have h45 := congrArg (fun L : List (List Nat) => L.tail.tail.headD []) hB
    change Q 45=[8,9,5,13,4,4,11,9,9] at h45
    exact Or.inr (Or.inl (by rw [h45]; rfl))
  · have h45 := congrArg (fun L : List (List Nat) => L.tail.tail.headD []) hC
    change Q 45=[8,9,5,13,4,4,3,6,14] at h45
    exact Or.inr (Or.inr (by rw [h45]; rfl))

theorem seven_one_terminal_sixteen_length
    (Q : Nat → List Nat)
    (hNine : 9≤(Q 43).length)
    (hRowsWhenNine : (Q 43).length=9 →
      ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49])
    (hSixteen : (Q 45).getLastD 0=16) : 10≤(Q 43).length := by
  have hNe : (Q 43).length≠9 := by
    intro hEq
    have hEnds := seven_one_three_cell_terminal_endpoints Q (hRowsWhenNine hEq)
    exact terminal_three_ne_sixteen ((Q 45).getLastD 0) hEnds hSixteen
  exact length_strict_after_nine ((Q 43).length) hNine hNe

theorem returning_phase39_seven_one_terminal_sixteen_length
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
  (
  (
  (    ((((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOnePhase42LengthTrace Q ∧ 9≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      SevenOneEarlyTerminalTrace Q ∧
      (((Q 41).getLastD 0=10 ∧ (Q 42).getLastD 0=2) ∨
       ((Q 41).getLastD 0=15 ∧ (Q 42).getLastD 0=11)))
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49])
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 45).getLastD 0=16 → 10≤(Q 43).length) := by
  have hKeep := returning_phase39_seven_one_three_cell_rows Q h W hPrefix
  refine ⟨hKeep,?_⟩
  intro hTen hSixteen
  exact seven_one_terminal_sixteen_length Q (hKeep.1.1.2 hTen).2
    (hKeep.2 hTen) hSixteen

#print axioms seven_one_three_cell_terminal_endpoints
#print axioms seven_one_terminal_sixteen_length
#print axioms returning_phase39_seven_one_terminal_sixteen_length

end PhaseFortyThreeFortyFiveSevenOneTerminalSixteenLength
end UniformCapLeftTailDynamics
