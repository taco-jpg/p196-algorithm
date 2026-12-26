import P196.N228RootSuffixObstruction.Bridge

/-! Source-only diagnosis of the original C12 NeutralPairCorrection failure.
The rejected private identity has coefficient 2 where the defining decimal
normalization gives 1. These local identities correct that suffix chain.
They do not assert the existence of either complete returning family, and
they do not prove or refute the original simultaneous-return statement. -/
namespace NeutralNineCap.EightBulkTwoNinesNeutralPairDiagnostic
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76RootSuffixObstruction
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem corrected_first_odd_image :
    oddTail [7,12,10,6,5] 0 5=[15,5,1,13,10,10] := by
  rfl

/-- A counterexample to the exact private identity rejected by C12.
The projection uses the defining digit recursion, independently of any
hypothesis about a returning family. -/
theorem rejected_first_odd_identity_false :
    ¬ oddTail [7,12,10,6,5] 0 5=[15,5,2,13,10,10] := by
  intro h
  have h12 : (1 : Nat)=2 :=
    congrArg (fun L : List Nat => L.getD 2 0) h
  exact (by decide : (1 : Nat)≠2) h12

theorem corrected_second_even_image (c : Nat) (hc : c≤1) :
    evenTail [15,5,1,13,10] c 1 0=[11,6,5,5,2] := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl|rfl <;> rfl

theorem corrected_third_odd_image :
    oddTail [11,6,5,5] 1 2=[3,13,10,10,4] := by
  rfl

theorem corrected_fourth_even_image (c : Nat) (hc : c≤1) :
    evenTail [3,13,10,10] c 0 4=[7,5,2,5] := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl|rfl <;> rfl

/-- Removing the actual border 5 from the corrected fourth image leaves
[7,5,2]. Its next odd image has terminal 4 after removal of border 10;
therefore the former terminal-8-or-9 contradiction is unavailable. -/
theorem corrected_phase_five_next_terminal (c : Nat) (hc : c≤1) :
    ∃ a, oddTail [7,5,2] c 5=[a,10,4,10] := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl|rfl
  · exact ⟨14, rfl⟩
  · exact ⟨15, rfl⟩

#print axioms rejected_first_odd_identity_false
#print axioms corrected_phase_five_next_terminal
end NeutralNineCap.EightBulkTwoNinesNeutralPairDiagnostic
