import P196.NeutralNineCap.EightBulkThirteenFourteenNineInnerAlphabet
import P196.NeutralNineCap.EightBulkFourthOneSeventhZero

/-! Intersect the genuine fourth-to-seventh prefix transport with the
same later phase9 predecessor profile. The original F18 profile remains
a conjunct, and its carry-zero alternative is unchanged. -/
namespace NeutralNineCap.EightBulkThirteenFourteenNineInnerFourthZero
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

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem profile_fourth_zero
    (r : Nat) (R : Nat → List Nat) (C J : Nat → Nat)
    (hOpen : OpeningWindows (fun t => wordAt r t++R t) C J)
    (P4 U5 P7 P8 : List Nat)
    (h4 : wordAt r 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10])
    (h5 : wordAt r 5++R 5=U5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2])
    (hU5window : U5=window P4 1 1 [(9+exitCarry P4 1)%10] [9] [])
    (hC4 : C 4=1) (hC5 : C 5=0) (hC6 : C 6=1)
    (hLow7 : lowInAt r 7=0)
    (hprefix : EightBulkPhaseThreeNineEighteenCarryOne.PrefixProfile r R C P7 P8)
    (hstep7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R 7) (wordAt r 8++R 8)) :
    exitCarry P4 1=0 := by
  have hP4b : bounded P4 := fun x hx => hOpen.source_bounded 4 (by decide) x (by
    rw [h4]
    exact List.mem_append_left _ hx)
  have hbit : exitCarry P4 1≤1 := exit_bound P4 1 (by decide) hP4b
  rcases bit (exitCarry P4 1) hbit with hzero|hone
  · exact hzero
  · apply False.elim
    obtain ⟨Q4,V5,U6,U7,U8,V9,c4,A,B,a,
      hc4,_hbc4,h4p,h5p,hU5carry,hA,h6,h7,_hP7,hB,_hB9,_hB16,
      _hP8,_hcrop,ha,_h9,hoptions,_h9one⟩ := hprefix
    have hQ4 : Q4=P4 := List.append_cancel_right (h4p.symm.trans h4)
    subst Q4
    have hc4one : c4=1 := by
      simpa only [hC4,hone] using hc4
    have hV5row : wordAt r 5++R 5=
        V5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2] := by
      simpa only [hc4,hC4] using h5p
    have hV5 : V5=U5 := List.append_cancel_right (hV5row.symm.trans h5)
    subst V5
    have hU5one : exitCarry U5 0=1 := by
      simpa only [hC5] using hU5carry
    have hA17 : A=17 := by
      simpa only [hc4one,Nat.reduceMul,Nat.reduceAdd] using hA
    have hrow5 : wordAt r 5++R 5=U5++[8,9,4,6,12,18,10,3,6,5,2] := by
      simpa only [hone,Nat.reduceAdd] using h5
    have hrow6 : wordAt r 6++R 6=U6++[17,18,8,13,5,18,1,7,12,10,4] := by
      simpa only [hA17] using h6
    have hrow7 : wordAt r 7++R 7=U7++[17,17,12,9,14,10,8,10,4,5] := by
      simpa only [hA17] using h7
    have hU7b : bounded U7 := fun x hx => hstep7.1 x (by
      rw [hrow7]
      exact List.mem_append_left _ hx)
    have hwindow : U5=window P4 1 1 [0] [9] [] := by
      simpa only [hone,Nat.reduceAdd,Nat.reduceMod] using hU5window
    have hzero7 := EightBulkFourthOneSeventhZero.fourth_one_forces_seventh_zero
      (fun t => wordAt r t++R t) C J hOpen P4 U5 U6 U7 hP4b hone
      hwindow hU5one hC5 hC6 hrow5 hrow6 hrow7 hU7b
    have hB15 : B=15 := by
      simpa only [hA17,hLow7,hzero7,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] using hB
    change a=(if B=9 then 6+exitCarry U8 (lowInAt r 8) else B-2) at ha
    have hnot : B≠9 := by
      rw [hB15]
      decide
    have ha13 : a=13 := by
      simpa only [if_neg hnot,hB15,Nat.reduceSub] using ha
    rw [ha13] at hoptions
    rcases hoptions with ⟨h9,_hc9⟩|h10|⟨h14,_hc14⟩
    · exact (by decide : (13:Nat)≠9) h9
    · exact (by decide : (13:Nat)≠10) h10
    · exact (by decide : (13:Nat)≠14) h14

def InnerOptions (R : Nat → List Nat) (T : List Nat) : Prop :=
  exitCarry T 1=0 ∨
    ∃ S D P4 U5 V : List Nat, ∃ s : Nat,
      T=S++[9] ∧ exitCarry S 1=1 ∧ S=V++[s] ∧
      (s=9 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=17 ∨ s=18) ∧
      word 3++R 3=D++[9,18,10,1,1,9,14,10,5,2,5,5] ∧ exitCarry D 0=0 ∧
      word 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] ∧ exitCarry P4 1=0 ∧
      word 5++R 5=U5++[7,9,4,6,12,18,10,3,6,5,2] ∧
      exitCarry U5 0=1 ∧ EightBulkNineInnerActualOpening.InnerWindows S D P4 U5

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenNineInnerAlphabet.RootProfile R Q ∧
    ∃ T : List Nat, Q=T++[9] ∧ InnerOptions R T

theorem returning_full_fourteen_fourteen_nine_inner_fourth_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprofile⟩ :=
    EightBulkThirteenFourteenNineInnerAlphabet.returning_full_fourteen_fourteen_nine_inner_alphabet
      k R hk h P hroot hzero
  obtain ⟨T,hQsplit,hoptions⟩ := hprofile.2
  obtain ⟨T0,hQsplit0,hcarryOptions⟩ := hprofile.1.2
  have hT0 : T0=T := List.append_cancel_right (hQsplit0.symm.trans hQsplit)
  rw [hT0] at hcarryOptions
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hOpen : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hOpenCut : OpeningWindows (fun t => wordAt 0 t++R t) C (fun _ => 9) := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hOpen
  have hstep7 : Accept (rightFrameAtCut 0 7) (wordAt 0 7++R 7) (wordAt 0 8++R 8) := by
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h 7 (by decide)
  have hnew : InnerOptions R T := by
    rcases hoptions with h0|⟨S,D,P4,U5,V,s,hT,hSone,hSsplit,hs,h3,hDzero,h4,h5,hU5one,hInner⟩
    · exact Or.inl h0
    · have hTone : exitCarry T 1=1 := by
        simp only [hT,exit_append,exitCarry,hSone,Nat.reduceAdd,Nat.reduceDiv]
      have hPrefix : ∃ P7 P8 : List Nat,
          EightBulkPhaseThreeNineEighteenCarryOne.PrefixProfile 0 R C P7 P8 := by
        rcases hcarryOptions with hTzero|⟨_S0,_D0,P7,P8,_hT,_hSone,_h3,_hDzero,
          _h7,_hcrop,_h8,hprefix⟩
        · exact False.elim ((by decide : (0:Nat)≠1) (hTzero.symm.trans hTone))
        · exact ⟨P7,P8,hprefix⟩
      obtain ⟨P7,P8,hprefix⟩ := hPrefix
      have h4cut : wordAt 0 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h4
      have h5cut : wordAt 0 5++R 5=
          U5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5
      have hInnerCopy := hInner
      obtain ⟨_U,_K,_hUb,_hKb,_hUrow,_hUzero,_hKrow,_hDrow,_hP4row,hU5window⟩ := hInnerCopy
      have hzero4 := profile_fourth_zero 0 R C (fun _ => 9) hOpenCut P4 U5 P7 P8
        h4cut h5cut hU5window (by rfl) (by rfl) (by rfl) (by rfl) hprefix hstep7
      have hrow5 : word 5++R 5=U5++[7,9,4,6,12,18,10,3,6,5,2] := by
        simpa only [hzero4,Nat.add_zero] using h5
      exact Or.inr ⟨S,D,P4,U5,V,s,hT,hSone,hSsplit,hs,h3,hDzero,h4,hzero4,
        hrow5,hU5one,hInner⟩
  exact ⟨Q,hP,hprofile,T,hQsplit,hnew⟩

theorem returning_cap_fourteen_fourteen_nine_inner_fourth_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_nine_inner_fourth_zero k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_nine_inner_fourth_zero
#print axioms returning_cap_fourteen_fourteen_nine_inner_fourth_zero
end NeutralNineCap.EightBulkThirteenFourteenNineInnerFourthZero
