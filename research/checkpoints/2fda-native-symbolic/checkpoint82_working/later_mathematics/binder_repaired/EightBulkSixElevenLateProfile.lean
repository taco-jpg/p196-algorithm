import P196.NeutralNineCap.EightBulkSixElevenTenSelection
import P196.NeutralNineCap.EightBulkPhaseFifteenNineElevenProfile

/-! Original full-return consumers of the actual phase15 late profile.
The additional edges remain at the original spatial cut and time. -/
namespace NeutralNineCap.EightBulkSixElevenLateProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPhaseFifteenNineElevenProfile

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<25) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge25 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<25) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

theorem returning_full_six_eleven_late_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P15, word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
      LateProfile 0 R P15 := by
  obtain ⟨_P3,_P8,_P9,_h3,_hc3,_h8,_h9,_hc9,hten⟩ :=
    EightBulkSixElevenTenSelection.returning_full_six_eleven_ten_profile k R hk h P hroot
  obtain ⟨_Q,_d,_P11,_P13,P15,_hP9,_opts,_h11,_hc11,_h13,_hc13,h15,hc15⟩ := hten
  have hsteps : ∀ t, 15≤t → t<25 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge25 k R hk h t ht
  have hlate := phase15_nine_eleven_profile 0 R P15 h15 hc15 hsteps
  have hrow : word 15++R 15=P15++[9,11,4] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h15
  have hcarry : exitCarry P15 (lowIn 15)=0 := by
    simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hc15
  exact ⟨P15,hrow,hcarry,hlate⟩

theorem returning_cap_six_eleven_late_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P15, word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
      LateProfile 0 R P15 := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_late_profile k R hk h (word 0++P) hfull

#print axioms returning_full_six_eleven_late_profile
#print axioms returning_cap_six_eleven_late_profile
end NeutralNineCap.EightBulkSixElevenLateProfile
