import P196.NeutralNineCap.EightBulkPhaseThreeSmallCarryRecurrence
import P196.NeutralNineCap.EightBulkSixElevenCorrelatedLatePredecessors

/-! Original full-return transport of the phase3-to9 carry recurrence,
with the entire correlated phase9-to15 and late crop profiles retained. -/
namespace NeutralNineCap.EightBulkSixElevenSmallCarryRecurrence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootProfile (R : Nat → List Nat) : Prop :=
  ∃ P3 P9 P15 : List Nat, ∃ j : Nat,
    word 3++R 3=P3++[9,14,10,5,2,5,5] ∧ exitCarry P3 0=0 ∧ j≤1 ∧
    word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
    EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15 ∧
    EightBulkPhaseNineLatePredecessors.PredecessorProfile 0 R P9 P15 j ∧
    EightBulkPhaseThreeSmallCarryRecurrence.RecurrenceProfile 0 R P3 P9 j

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

theorem returning_full_six_eleven_small_carry_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    RootProfile R := by
  obtain ⟨P3,P8,_P9old,h3,hc3,h8,_h9old,_hc9old,_oldprofile⟩ :=
    EightBulkSixElevenTenSelection.returning_full_six_eleven_ten_profile k R hk h P hroot
  obtain ⟨P9,P15,j,hj,h9,hc9,h15,hc15,hlate,hcorrelated⟩ :=
    EightBulkSixElevenCorrelatedLatePredecessors.returning_full_six_eleven_correlated_late_predecessors
      k R hk h P hroot
  have h3cut : wordAt 0 3++R 3=P3++[9,14,10,5,2,5,5] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h3
  have hc3cut : exitCarry P3 (lowInAt 0 3)=0 := by
    change exitCarry P3 0=0
    exact hc3
  have h8cut : wordAt 0 8++R 8=P8++[1,18,0,9,10,10] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h8
  have h9cut : wordAt 0 9++R 9=P9++[2+4*j,10,9,10,0,2] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9
  have hc9cut : exitCarry P9 (lowInAt 0 9)=j := by
    simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hc9
  have hsteps : ∀ t, 3≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 15<27))
  have hrec := EightBulkPhaseThreeSmallCarryRecurrence.phase3_small_carry_recurrence
    0 R P3 P8 P9 j hj h3cut hc3cut h8cut h9cut hc9cut hsteps
  exact ⟨P3,P9,P15,j,h3,hc3,hj,h15,hc15,hlate,hcorrelated,hrec⟩

theorem returning_cap_six_eleven_small_carry_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    RootProfile R := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_small_carry_recurrence k R hk h (word 0++P) hfull

#print axioms returning_full_six_eleven_small_carry_recurrence
#print axioms returning_cap_six_eleven_small_carry_recurrence
end NeutralNineCap.EightBulkSixElevenSmallCarryRecurrence
