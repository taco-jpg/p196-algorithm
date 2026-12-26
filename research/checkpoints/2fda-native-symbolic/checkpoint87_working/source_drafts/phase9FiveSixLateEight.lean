import P196.NeutralNineCap.EightBulkPhaseNineFiveSixOneProfile
import P196.NeutralNineCap.EightBulkPhaseFifteenSevenEightDoubleNine
import P196.NeutralNineCap.EightBulkThirteenFourteenZeroLateProfile

/-! The same actual phase9/phase15 chain forces its phase15 predecessor8.
The competing predecessor9 would force one more coefficient7/8, whose
true six-edge continuation forces forbidden phase21 coefficient3. -/
namespace NeutralNineCap.EightBulkPhaseNineFiveSixLateEight
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem nine_predecessor_zero (c : Nat)
    (h : EightBulkPhaseFifteenLatePredecessors.PredecessorOptions 9 c) : c=0 := by
  rcases h with h|h|h|h|h|h <;> omega

private theorem eight_or_nine (s q c : Nat) (hs : s=8+q)
    (h : EightBulkPhaseFifteenLatePredecessors.PredecessorOptions s c) :
    s=8 ∨ s=9 := by
  rcases h with h|h|h|h|h|h <;> omega

private theorem three_impossible (a c : Nat)
    (h : EightBulkPhaseTwentyOneFivePredecessors.PredecessorOptions a c)
    (ha : a=3) : False := by
  rcases h with h|h|h <;> omega

/-- This reduction uses the P15 witness already present in the supplied
actual late profile; it does not choose a new compatible predecessor chain. -/
theorem phase9_five_six_late_eight
    (r : Nat) (R : Nat → List Nat) (N P15 : List Nat) (j : Nat) (hj : j≤1)
    (hrow9 : wordAt r 9++R 9=N++[5+j,1,2,10,9,10,0,2])
    (hrow15 : wordAt r 15++R 15=P15++[9,11,4])
    (hlate : EightBulkPhaseFifteenLatePredecessors.PredecessorProfile r R P15)
    (hsteps : ∀ t, 9≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ Q15 : List Nat, P15=Q15++[8] := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have hsteps9 : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (X t) (X (t+1)) := by
    intro t htlo hthi
    exact hsteps t htlo (Nat.lt_trans hthi (by decide : 15<21))
  obtain ⟨_P10,_P11,_P12,_P13,_P14,V15,_F,_G,_H,_I,_Z,q,A,_c9,_c11,_c12,_c13,_c14,
    _hc9,_hc11,_hc12,_hc13,_hc14,_hcb9,_hcb11,_hcb12,_hcb13,_hcb14,
    _hF,_hG,_hH,_hI,_hZ,_hq,_hA,_hIoptions,_h10,_h11,_h12,_h13,_h14,h15⟩ :=
    EightBulkPhaseNineFiveSixOneProfile.phase9_five_six_one_profile r X N j hj hsteps9 hrow9
  obtain ⟨Q15,_Q16,_Q17,_Q18,_Q19,_Q20,Q21,s,_H,_G,_F,_E,_D,a,
    hP15,hoptions,_hcrop,_h16,_hc16,_h17,_hc17,_h18,_h19,_hc19,_h20,h21,hoptions21⟩ := hlate
  have hlast : Q15++[s]=(V15++[A])++[8+q] := by
    have hh : (Q15++[s])++[9,11,4]=((V15++[A])++[8+q])++[9,11,4] := by
      simpa only [X,hP15,List.append_assoc,List.cons_append,List.nil_append] using hrow15.symm.trans h15
    exact List.append_cancel_right hh
  have hs : s=8+q := last_cell_eq Q15 (V15++[A]) s (8+q) hlast
  rcases eight_or_nine s q (exitCarry Q15 (lowInAt r 15)) hs hoptions with hs8|hs9
  · exact ⟨Q15,by simpa only [hs8] using hP15⟩
  · have hcQ15 : exitCarry Q15 (lowInAt r 15)=0 :=
      nine_predecessor_zero _ (by simpa only [hs9] using hoptions)
    have hrow15nine : X 15=Q15++[9,9,11,4] := by
      simpa only [X,hP15,hs9,List.append_assoc,List.cons_append,List.nil_append] using hrow15
    obtain ⟨U15,B,hB,_hQ15,hnew15⟩ :=
      EightBulkPhaseNineFiveSixOneProfile.phase9_five_six_one_nine_boundary
        r X N Q15 j hj hsteps9 hrow9 hrow15nine hcQ15
    have hsteps15 : ∀ t, 15≤t → t<21 →
        Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1)) := by
      intro t htlo hthi
      exact hsteps t (Nat.le_trans (by decide : 9≤15) htlo) hthi
    have ha3 :=
      EightBulkPhaseFifteenSevenEightDoubleNine.phase15_seven_eight_double_nine_terminal
        r R U15 Q21 B a hB hnew15 hsteps15 h21
    exact False.elim (three_impossible a (exitCarry Q21 (lowInAt r 21)) hoptions21 ha3)

def OriginalProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenZeroLateProfile.CorrelatedProfile R Q ∧
    ∃ P15 Q15 : List Nat,
      word 15++R 15=P15++[9,11,4] ∧ P15=Q15++[8] ∧
      EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15

theorem returning_full_fourteen_fourteen_late_eight
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ OriginalProfile R Q := by
  obtain ⟨Q,hPsplit,hcorr⟩ :=
    EightBulkThirteenFourteenZeroLateProfile.returning_full_fourteen_fourteen_zero_late_profile
      k R hk h P hroot hzero
  have hcopy := hcorr
  obtain ⟨_hopening,_N,_Q7,_Q8,P9,P15,_P7,_P8,V9,c,
    _h3,_hcN,_h7,_hcQ7,_h8,h9,_hcP9,_hcrop,_hprofile,h15,_hcP15,hlate,_hcorrelated,
    _hc,hcb,_hQ7,_hQ8,_hA8,hP9,_hcV9,_hoptions⟩ := hcopy
  have h9cut : wordAt 0 9++R 9=V9++[5+c,1,2,10,9,10,0,2] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,
      hP9,List.append_assoc,List.cons_append,List.nil_append] using h9
  have h15cut : wordAt 0 15++R 15=P15++[9,11,4] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h15
  have hsteps : ∀ t, 9≤t → t<21 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 21<27))
  obtain ⟨Q15,hP15⟩ := phase9_five_six_late_eight 0 R V9 P15 c hcb h9cut h15cut hlate hsteps
  exact ⟨Q,hPsplit,hcorr,P15,Q15,h15,hP15,hlate⟩

theorem returning_cap_fourteen_fourteen_late_eight
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ OriginalProfile R Q := by
  exact returning_full_fourteen_fourteen_late_eight k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms phase9_five_six_late_eight
#print axioms returning_full_fourteen_fourteen_late_eight
#print axioms returning_cap_fourteen_fourteen_late_eight
end NeutralNineCap.EightBulkPhaseNineFiveSixLateEight
