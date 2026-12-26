import P196.NeutralNineCap.EightBulkThirteenFourteenNineDescent
import P196.NeutralNineCap.EightBulkPhaseThreeNineEighteenCarryOne

/-! Retain the original F18 profile and the same crop7 witnesses while
propagating the carry-one nine descent to its inner phase5 carry. -/
namespace NeutralNineCap.EightBulkThirteenFourteenNineInnerCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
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

def InnerOptions (R : Nat → List Nat) (T : List Nat) : Prop :=
  exitCarry T 1=0 ∨
    ∃ S D P7 P8 : List Nat, T=S++[9] ∧ exitCarry S 1=1 ∧
      word 3++R 3=D++[9,18,10,1,1,9,14,10,5,2,5,5] ∧ exitCarry D 0=0 ∧
      word 7++R 7=P7++[12,9,14,10,8,10,4,5] ∧
      aligned P7 (lowInAt 0 7) 1=[0]++P8 ∧
      word 8++R 8=P8++[6,0,10,1,18,0,9,10,10] ∧
      EightBulkPhaseThreeNineEighteenCarryOne.PrefixProfile 0 R
        (fun t => if t%2=0 then 1 else 0) P7 P8

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenNineDescent.RootProfile R Q ∧
    ∃ T : List Nat, Q=T++[9] ∧ InnerOptions R T

theorem returning_full_fourteen_fourteen_nine_inner_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprofile⟩ :=
    EightBulkThirteenFourteenNineDescent.returning_full_fourteen_fourteen_nine_descent
      k R hk h P hroot hzero
  have hprior : EightBulkThirteenFourteenNineCarryOne.RootProfile R Q := hprofile.1
  have hbase : EightBulkThirteenFourteenEightCarryProfile.RootProfile R Q := hprior.1.1
  have hcorrelated : EightBulkThirteenFourteenZeroLateProfile.CorrelatedProfile R Q := hbase.1.1
  obtain ⟨T,hQsplit,hoptions⟩ := hprofile.2
  have hnew : InnerOptions R T := by
    rcases hoptions with h0|⟨S,D,hT,hSone,h3,hDzero⟩
    · exact Or.inl h0
    · obtain ⟨P7F,_P8F,_V9F,_Q15,_P16,_P17,_P18,_P19,_P20,P21,
        h7F,h7one,_hcropF,_h9F,_h15,_hc15,_hcarry15,_hcrop15,
        _h16,_h17,_hc17,_h18,_h19,_hc19,_h20,h21,hzero21⟩ := hprior.2
      obtain ⟨_N0,_Q70,_Q8,_P9,_P15,_P70,_P80,_V90,_c0,
        _h30,_hc30,_h70,_hc70,h80,_h90,_hc90,_hcrop0,hprefix,
        _h150,_hc150,_hlate,_h9late,_hc0,_hcb0,_hQ70,_hQ80,_hcrop00,_hP90,_hcb90,_hcases⟩ :=
        hcorrelated.2
      obtain ⟨_P5,_P6,P7,P8,_V9,c,hc,_hcb,_hrow5,_hzero5,
        _h6,h7,_hQ7,hQ8,hcrop,_h9,_hP9⟩ := hprefix
      have hP7eq : P7=P7F := List.append_cancel_right (h7.symm.trans h7F)
      have hc1 : c=1 := hc.trans (by rw [hP7eq]; exact h7one)
      have h8 : word 8++R 8=P8++[6,0,10,1,18,0,9,10,10] := by
        simpa only [hQ8,hc1,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using h80
      let X : Nat → List Nat := fun t => word t++R t
      let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
      have hOpen : OpeningWindows X C (fun _ => 9) :=
        existingSevenTailOpeningWindows k R hk h
      have hOpenCut : OpeningWindows (fun t => wordAt 0 t++R t) C (fun _ => 9) := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hOpen
      have h3cut : wordAt 0 3++R 3=D++[9,18,10,1,1,9,14,10,5,2,5,5] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h3
      have h7cut : wordAt 0 7++R 7=P7++[12,9,14,10,8,10,4,5] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
      have h8cut : wordAt 0 8++R 8=P8++[6,0,10,1,18,0,9,10,10] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h8
      have hsteps : ∀ t, 7≤t → t<27 →
          Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
        intro t _ht htt
        simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
          actual_edge27 k R hk h t htt
      have hinner := EightBulkPhaseThreeNineEighteenCarryOne.phase3_nine_eighteen_carry_one
        0 R C (fun _ => 9) hOpenCut D P7 P8 P21 h3cut hDzero h7cut hcrop h8cut h21 hzero21 hsteps
      exact Or.inr ⟨S,D,P7,P8,hT,hSone,h3,hDzero,h7,hcrop,h8,hinner⟩
  exact ⟨Q,hP,hprofile,T,hQsplit,hnew⟩

theorem returning_cap_fourteen_fourteen_nine_inner_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_nine_inner_carry k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_nine_inner_carry
#print axioms returning_cap_fourteen_fourteen_nine_inner_carry
end NeutralNineCap.EightBulkThirteenFourteenNineInnerCarry
