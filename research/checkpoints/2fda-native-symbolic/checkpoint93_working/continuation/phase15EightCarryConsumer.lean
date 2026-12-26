import P196.NeutralNineCap.EightBulkPhaseFifteenEightCarryProfile
import P196.NeutralNineCap.EightBulkPhaseNineFiveSixLateEight

/-! The three retained carries are attached to the original phase15
and phase21 witnesses, with the full earlier root profile unchanged. -/
namespace NeutralNineCap.EightBulkThirteenFourteenEightCarryProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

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

theorem correlated_late_eight_carries
    (r : Nat) (R : Nat → List Nat) (P15 Q15 : List Nat)
    (hrow15 : wordAt r 15++R 15=P15++[9,11,4])
    (hP15 : P15=Q15++[8])
    (hlate : EightBulkPhaseFifteenLatePredecessors.PredecessorProfile r R P15)
    (hsteps : ∀ t, 15≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ P21 : List Nat, ∃ a : Nat,
      wordAt r 21++R 21=P21++[a,5] ∧
      EightBulkPhaseFifteenEightCarryProfile.Profile r R Q15 P21 a := by
  obtain ⟨_Q15,_Q16,_Q17,_Q18,_Q19,_Q20,P21,_s,_H,_G,_F,_E,_D,a,
    _hP15,_hoptions,_hcrop,_h16,_hc16,_h17,_hc17,_h18,_h19,_hc19,_h20,h21,hoptions21⟩ := hlate
  have h15 : wordAt r 15++R 15=Q15++[8,9,11,4] := by
    simpa only [hP15,List.append_assoc,List.cons_append,List.nil_append] using hrow15
  have hoptions : EightBulkPhaseFifteenEightCarryProfile.TerminalOptions
      a (exitCarry P21 (lowInAt r 21)) := by
    simpa only [EightBulkPhaseFifteenEightCarryProfile.TerminalOptions,
      EightBulkPhaseTwentyOneFivePredecessors.PredecessorOptions] using hoptions21
  exact ⟨P21,a,h21,
    EightBulkPhaseFifteenEightCarryProfile.phase15_eight_carry_profile
      r R Q15 P21 a h15 h21 hoptions hsteps⟩

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkPhaseNineFiveSixLateEight.OriginalProfile R Q ∧
    ∃ P15 Q15 P21 : List Nat, ∃ a : Nat,
      word 15++R 15=P15++[9,11,4] ∧ P15=Q15++[8] ∧
      EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15 ∧
      wordAt 0 21++R 21=P21++[a,5] ∧
      EightBulkPhaseFifteenEightCarryProfile.Profile 0 R Q15 P21 a

theorem returning_full_fourteen_fourteen_eight_carry_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hPsplit,horiginal⟩ :=
    EightBulkPhaseNineFiveSixLateEight.returning_full_fourteen_fourteen_late_eight
      k R hk h P hroot hzero
  have hcopy := horiginal
  obtain ⟨_hcorr,P15,Q15,h15,hP15,hlate⟩ := hcopy
  have h15cut : wordAt 0 15++R 15=P15++[9,11,4] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h15
  have hsteps : ∀ t, 15≤t → t<21 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 21<27))
  obtain ⟨P21,a,h21,hprofile⟩ :=
    correlated_late_eight_carries 0 R P15 Q15 h15cut hP15 hlate hsteps
  exact ⟨Q,hPsplit,horiginal,P15,Q15,P21,a,h15,hP15,hlate,h21,hprofile⟩

theorem returning_cap_fourteen_fourteen_eight_carry_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_eight_carry_profile k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms correlated_late_eight_carries
#print axioms returning_full_fourteen_fourteen_eight_carry_profile
#print axioms returning_cap_fourteen_fourteen_eight_carry_profile
end NeutralNineCap.EightBulkThirteenFourteenEightCarryProfile
