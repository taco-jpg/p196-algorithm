import P196.NeutralNineCap.EightBulkPhaseFifteenLatePredecessors
import P196.NeutralNineCap.EightBulkSixElevenLateZeroProfile

/-! Apply the genuine late-prefix comparison to the original full-return
w11/v6 root. No cap-width bound or clock substitution is introduced. -/
namespace NeutralNineCap.EightBulkSixElevenLatePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPhaseFifteenLatePredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

theorem returning_full_six_eleven_late_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P15, word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
      PredecessorProfile 0 R P15 := by
  obtain ⟨P15,h15,hc15,hprofile⟩ :=
    EightBulkSixElevenLateZeroProfile.returning_full_six_eleven_late_zero_profile
      k R hk h P hroot
  obtain ⟨P16,P17,_P18,P19,_P20,P21,_hprefix,h16,hc16,h17,hc17,
      _h18,h19,hc19,_h20,h21,hc21⟩ := hprofile
  have h15cut : wordAt 0 15++R 15=P15++[9,11,4] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h15
  have hc15cut : exitCarry P15 (lowInAt 0 15)=0 := by
    simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hc15
  have hsteps : ∀ t, 15≤t → t<27 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t ht
  exact ⟨P15,h15,hc15,phase15_zero_rows_predecessors 0 R P15 P16 P17 P19 P21
    h15cut hc15cut h16 hc16 h17 hc17 h19 hc19 h21 hc21 hsteps⟩

theorem returning_cap_six_eleven_late_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P15, word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
      PredecessorProfile 0 R P15 := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_late_predecessors k R hk h (word 0++P) hfull

#print axioms returning_full_six_eleven_late_predecessors
#print axioms returning_cap_six_eleven_late_predecessors
end NeutralNineCap.EightBulkSixElevenLatePredecessors
