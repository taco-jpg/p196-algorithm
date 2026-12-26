import P196.NeutralNineCap.EightBulkPhaseNineLatePredecessors
import P196.NeutralNineCap.EightBulkSixElevenLatePredecessors
import P196.NeutralNineCap.EightBulkSixElevenTenSelection

/-! Correlate the original phase9 and phase15 genuine predecessors.
The complete phase15 profile, including its actual crop inlet and all
eight surviving coefficient/carry cases, is retained beside the earlier rows. -/
namespace NeutralNineCap.EightBulkSixElevenCorrelatedLatePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def CorrelatedProfile (R : Nat → List Nat) : Prop :=
  ∃ P9 P15 : List Nat, ∃ j : Nat,
    j≤1 ∧ word 9++R 9=P9++[2+4*j,10,9,10,0,2] ∧
    exitCarry P9 (lowIn 9)=j ∧
    word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowIn 15)=0 ∧
    EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15 ∧
    EightBulkPhaseNineLatePredecessors.PredecessorProfile 0 R P9 P15 j

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem late_options_lower (s c : Nat)
    (h : EightBulkPhaseFifteenLatePredecessors.PredecessorOptions s c) : 4≤s := by
  unfold EightBulkPhaseFifteenLatePredecessors.PredecessorOptions at h
  omega

private theorem late_lower (R : Nat → List Nat) (P15 : List Nat)
    (h : EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15) :
    ∃ Q : List Nat, ∃ s : Nat, P15=Q++[s] ∧ 4≤s := by
  obtain ⟨Q15,_Q16,_Q17,_Q18,_Q19,_Q20,_Q21,s,_h,_g,_f,_e,_d,_a,hP,hs,_rest⟩ := h
  exact ⟨Q15,s,hP,late_options_lower s (exitCarry Q15 (lowInAt 0 15)) hs⟩

private theorem predecessor_index (d c : Nat)
    (h : (d=2 ∧ c=0) ∨ (d=6 ∧ c=1)) :
    ∃ j : Nat, j≤1 ∧ d=2+4*j ∧ c=j := by
  rcases h with ⟨hd,hc⟩|⟨hd,hc⟩
  · exact ⟨0,by decide,by simpa only [Nat.mul_zero,Nat.add_zero] using hd,hc⟩
  · exact ⟨1,by decide,by simpa only [Nat.mul_one,Nat.reduceAdd] using hd,hc⟩

theorem returning_full_six_eleven_correlated_late_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    CorrelatedProfile R := by
  obtain ⟨_P3,_P8,P9,_h3,_hc3,_h8,h9,_hc9,hten⟩ :=
    EightBulkSixElevenTenSelection.returning_full_six_eleven_ten_profile k R hk h P hroot
  obtain ⟨Q9,d,P11,P13,_P15old,hP9,hd,h11,hc11,h13,hc13,_h15old,_hc15old⟩ := hten
  obtain ⟨j,hj,hdj,hc9⟩ := predecessor_index d (exitCarry Q9 (lowInAt 0 9)) hd
  obtain ⟨P15,h15,hc15,hlate⟩ :=
    EightBulkSixElevenLatePredecessors.returning_full_six_eleven_late_predecessors
      k R hk h P hroot
  have h9cut : wordAt 0 9++R 9=Q9++[2+4*j,10,9,10,0,2] := by
    have hh : wordAt 0 9++R 9=P9++[10,9,10,0,2] := by
      simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9
    simpa only [hP9,hdj,List.append_assoc,List.singleton_append] using hh
  have h9original : word 9++R 9=Q9++[2+4*j,10,9,10,0,2] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9cut
  have hc9original : exitCarry Q9 (lowIn 9)=j := by
    simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hc9
  have h15cut : wordAt 0 15++R 15=P15++[9,11,4] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h15
  have hc15cut : exitCarry P15 (lowInAt 0 15)=0 := by
    simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hc15
  have hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 15<27))
  have hcomp := EightBulkPhaseNineLatePredecessors.phase9_late_predecessors
    0 R Q9 P11 P13 P15 j hj h9cut hc9 h11 hc11 h13 hc13 h15cut hc15cut
    (late_lower R P15 hlate) hsteps
  exact ⟨Q9,P15,j,hj,h9original,hc9original,h15,hc15,hlate,hcomp⟩

theorem returning_cap_six_eleven_correlated_late_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    CorrelatedProfile R := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_correlated_late_predecessors k R hk h (word 0++P) hfull

#print axioms returning_full_six_eleven_correlated_late_predecessors
#print axioms returning_cap_six_eleven_correlated_late_predecessors
end NeutralNineCap.EightBulkSixElevenCorrelatedLatePredecessors
