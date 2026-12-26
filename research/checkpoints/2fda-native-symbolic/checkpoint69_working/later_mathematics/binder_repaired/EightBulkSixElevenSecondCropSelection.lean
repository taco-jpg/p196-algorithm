import P196.NeutralNineCap.EightBulkPhaseTenSeventeenResetObstruction
import P196.NeutralNineCap.EightBulkSixElevenNineBoundaryProfile
import P196.NeutralNineCap.EightBulkPhaseNineEighteenNineProfile

/-! Exclude the large phase9 branch using two genuine prefix resets.
The original six-eleven family must therefore take the coefficient9
phase3 boundary and one of the two correlated small second-crop rows. -/
namespace NeutralNineCap.EightBulkSixElevenSecondCropSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def SmallRootProfile (R : Nat → List Nat) : Prop :=
  ∃ P3 P9 P15 : List Nat, ∃ j : Nat,
    j≤1 ∧ word 3++R 3=P3++[9,14,10,5,2,5,5] ∧ exitCarry P3 0=0 ∧
    word 9++R 9=P9++[9+j,9,10,0,2] ∧ exitCarry P9 (lowIn 9)=1-j ∧
    word 15++R 15=P15++[10+j,4] ∧ exitCarry P15 (lowIn 15)=0

private theorem image9_zero :
    oddTail [18,9,10,0,2] 0 5=[17,0,1,1,4,10] := by rfl

/-- The actual large-leading phase9 profile is impossible. -/
theorem phase9_eighteen_nine_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 9++R 9=P++[18,9,10,0,2])
    (hsteps : ∀ t, 9≤t → t<19 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  obtain ⟨hc9,hprofile⟩ :=
    EightBulkPhaseNineEighteenNineProfile.phase9_eighteen_nine_profile r R P hroot hsteps
  obtain ⟨P11,P13,_,hrow11,hzero11,hrow13,hzero13,_⟩ := hprofile
  have h9 := hsteps 9 (by decide) (by decide)
  have h9' : Accept (rightFrameAtCut r 9) (P++[18,9,10,0,2])
      (wordAt r 10++R 10) := by
    rw [←hroot]
    exact h9
  have hw9 := existingCorridorAdvanceWindow9 r (P++[18,9,10,0,2])
    (wordAt r 10++R 10) h9'
  obtain ⟨P10,hP10⟩ := odd_window_split P [18,9,10,0,2] (lowInAt r 9) 5
  have hX10 : wordAt r 10++R 10=P10++[17,0,1,1,4] := by
    have hh := hP10.symm.trans hw9
    rw [hc9,image9_zero] at hh
    have he : (P10++[17,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  exact EightBulkPhaseTenSeventeenResetObstruction.phase10_seventeen_two_resets_impossible
    r R P10 P11 P13 hX10 hrow11 hzero11 hrow13 hzero13
    (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 9≤10) htlo)
      (Nat.lt_trans hthi (by decide : 13<19)))

/-- The original phase3 coefficient is9; the phase15 coefficient is10
or11 with carry0 on the same actual prefix. -/
theorem returning_full_six_eleven_small_second_crop
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    SmallRootProfile R := by
  obtain ⟨P3,a3,P9,a9,P15,a15,h3,hc3,h9,h15,hcases⟩ :=
    EightBulkSixElevenNineBoundaryProfile.returning_full_six_eleven_second_crop_profile
      k R hk h P hroot
  rcases hcases with hlarge|hsmall
  · have h9cut : wordAt 0 9++R 9=P9++[18,9,10,0,2] := by
      simpa only [hlarge.2.1,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9
    have hsteps : ∀ t, 9≤t → t<19 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
          (wordAt 0 (t+1)++R (t+1)) := by
      intro t _ht ht
      simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
        Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
    exact False.elim (phase9_eighteen_nine_impossible 0 R P9 h9cut hsteps)
  · rcases hsmall with ⟨ha3,j,hj,ha9,ha15,hc9,hc15⟩
    have h3final : word 3++R 3=P3++[9,14,10,5,2,5,5] := by
      simpa only [ha3] using h3
    have h9final : word 9++R 9=P9++[9+j,9,10,0,2] := by
      simpa only [ha9] using h9
    have h15final : word 15++R 15=P15++[10+j,4] := by
      simpa only [ha15] using h15
    exact ⟨P3,P9,P15,j,hj,h3final,hc3,h9final,hc9,h15final,hc15⟩

theorem returning_cap_six_eleven_small_second_crop
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    SmallRootProfile R := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_small_second_crop k R hk h (word 0++P) hfull

#print axioms phase9_eighteen_nine_impossible
#print axioms returning_full_six_eleven_small_second_crop
#print axioms returning_cap_six_eleven_small_second_crop
end NeutralNineCap.EightBulkSixElevenSecondCropSelection
