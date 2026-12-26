import P196.NeutralNineCap.EightBulkPhaseSeventeenTwelveResetObstruction
import P196.NeutralNineCap.EightBulkSixElevenLateProfile

/-! Remove the phase17 carry1 branch while retaining the complete
actual late rows and the original cropped-prefix equality. -/
namespace NeutralNineCap.EightBulkSixElevenLateZeroProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPhaseFifteenNineElevenProfile
open NeutralNineCap.EightBulkPhaseSeventeenTwelveResetObstruction

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def ZeroProfile (r : Nat) (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ P16 P17 P18 P19 P20 P21 : List Nat,
    aligned P (lowInAt r 15) 1=[vPrevAt r 15]++P16 ∧
    wordAt r 16++R 16=P16++[9,2,9,10] ∧
    exitCarry P16 (lowInAt r 16)=1 ∧
    wordAt r 17++R 17=P17++[12,12,0] ∧
    exitCarry P17 (lowInAt r 17)=0 ∧
    wordAt r 18++R 18=P18++[5,5,1] ∧
    wordAt r 19++R 19=P19++[10,6] ∧
    exitCarry P19 (lowInAt r 19)=1 ∧
    wordAt r 20++R 20=P20++[1,13] ∧
    wordAt r 21++R 21=P21++[5] ∧
    exitCarry P21 (lowInAt r 21)=0

private theorem bit_options (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega

private theorem fixed_from_late
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hprofile : LateProfile r R P)
    (hsteps : ∀ t, 16≤t → t<20 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ZeroProfile r R P := by
  obtain ⟨P16,P17,P18,P19,P20,P21,b,hb,hprefix,h16,hc16,h17,hc17,h18,h19,hc19,h20,h21,hc21⟩ :=
    hprofile
  have hbzero : b=0 := by
    rcases bit_options b hb with hzero|hone
    · exact hzero
    · have hc17one : exitCarry P17 (lowInAt r 17)=1 := by
        simpa only [hone] using hc17
      have h19one : wordAt r 19++R 19=P19++[11,6] := by
        simpa only [hone,Nat.reduceAdd] using h19
      exact False.elim (phase17_twelve_one_prefix_impossible r R P16 P17 P19
        h16 hc16 h17 hc17one h19one hc19 hsteps)
  refine ⟨P16,P17,P18,P19,P20,P21,hprefix,h16,hc16,h17,?_,?_,?_,hc19,?_,?_,hc21⟩
  · simpa only [hbzero] using hc17
  · simpa only [hbzero,Nat.add_zero] using h18
  · simpa only [hbzero,Nat.add_zero] using h19
  · simpa only [hbzero,Nat.mul_zero,Nat.add_zero] using h20
  · simpa only [hbzero,Nat.mul_zero,Nat.add_zero] using h21

theorem phase15_nine_eleven_zero_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 15++R 15=P++[9,11,4])
    (hzero : exitCarry P (lowInAt r 15)=0)
    (hsteps : ∀ t, 15≤t → t<25 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ZeroProfile r R P :=
  fixed_from_late r R P (phase15_nine_eleven_profile r R P hroot hzero hsteps)
    (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 15≤16) htlo)
      (Nat.lt_trans hthi (by decide : 20<25)))

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<25) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge25 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<25) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

theorem returning_full_six_eleven_late_zero_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P15, word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
      ZeroProfile 0 R P15 := by
  obtain ⟨P15,h15,hc15,hprofile⟩ :=
    EightBulkSixElevenLateProfile.returning_full_six_eleven_late_profile k R hk h P hroot
  have hsteps : ∀ t, 16≤t → t<20 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge25 k R hk h t (Nat.lt_trans ht (by decide : 20<25))
  exact ⟨P15,h15,hc15,fixed_from_late 0 R P15 hprofile hsteps⟩

theorem returning_cap_six_eleven_late_zero_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P15, word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
      ZeroProfile 0 R P15 := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_late_zero_profile k R hk h (word 0++P) hfull

#print axioms phase15_nine_eleven_zero_profile
#print axioms returning_full_six_eleven_late_zero_profile
#print axioms returning_cap_six_eleven_late_zero_profile
end NeutralNineCap.EightBulkSixElevenLateZeroProfile
