import P196.NeutralNineCap.EightBulkSeventeenElevenBridge
import P196.NeutralNineCap.EightBulkElevenPredecessors

/-! Compose the remaining root17 branch with the actual phase5
predecessor classification. No transition table is introduced. -/
namespace NeutralNineCap.EightBulkSeventeenElevenOptions
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The actual phase5 predecessor has one of six correlated carry pairs. -/
theorem returning_full_seventeen_phase_five_options
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[17,9,0,1,1,4]) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧
      ((D=5 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=7 ∧ exitCarry P5 (lowInAt 0 5)=1) ∨
       (D=8 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=9 ∧ exitCarry P5 (lowInAt 0 5)=1) ∨
       (D=10 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=14 ∧ exitCarry P5 (lowInAt 0 5)=1)) := by
  obtain ⟨P5,D,h5,hD⟩ :=
    EightBulkSeventeenElevenBridge.returning_full_seventeen_eleven_predecessor
      k R hk h P hroot
  refine ⟨P5,D,h5,?_⟩
  apply EightBulkElevenPredecessors.phase_five_eleven_predecessor_options
    0 R P5 D hD h5
  intro t _htlo hthi
  have he := existingCorridorMiddleEdge k R hk h t
    (Nat.lt_of_le_of_lt hthi (by decide : 18<19))
  simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
    Nat.zero_mod,Nat.add_zero] using he

/-- Free-cap form retaining the complete bulk and its actual prefix. -/
theorem returning_cap_seventeen_phase_five_options
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[17,9,0,1,1,4]) :
    ∃ P5 D, word 5++R 5=P5++[D,11,11,11,6] ∧
      ((D=5 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=7 ∧ exitCarry P5 (lowInAt 0 5)=1) ∨
       (D=8 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=9 ∧ exitCarry P5 (lowInAt 0 5)=1) ∨
       (D=10 ∧ exitCarry P5 (lowInAt 0 5)=0) ∨
       (D=14 ∧ exitCarry P5 (lowInAt 0 5)=1)) := by
  apply returning_full_seventeen_phase_five_options k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_phase_five_options
#print axioms returning_cap_seventeen_phase_five_options
end NeutralNineCap.EightBulkSeventeenElevenOptions
