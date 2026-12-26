import P196.NeutralNineCap.EightBulkThirteenFourteenZeroOpeningProfile
import P196.NeutralNineCap.EightBulkPhaseThreeTenOneOneProfile
import P196.NeutralNineCap.EightBulkPhaseNineFiveOneZeroObstruction
import P196.NeutralNineCap.EightBulkSixElevenSmallCarryRecurrence
import P196.NeutralNineCap.EightBulkAfterCropTail

/-! The original fourteen-before-fourteen-thirteen zero branch retains
one genuine crop7-to-phase15 chain. In its phase9 [5+c,1,2,...] profile,
c=0 requires incoming carry1 before5; the pair(5,0) is excluded. -/
namespace NeutralNineCap.EightBulkThirteenFourteenZeroLateProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Every displayed prefix belongs to the same original full return.
The phase15 profile retains s=9 with reverse inlet1 and the F=18 boundary. -/
def CorrelatedProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenZeroOpeningProfile.OpeningProfile R Q ∧
  ∃ N Q7 Q8 P9 P15 P7 P8 V9 : List Nat, ∃ c : Nat,
    word 3++R 3=N++[10,1,1,9,14,10,5,2,5,5] ∧ exitCarry N 0=1 ∧
    word 7++R 7=Q7++[14,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=1 ∧
    word 8++R 8=Q8++[10,1,18,0,9,10,10] ∧
    word 9++R 9=P9++[2,10,9,10,0,2] ∧ exitCarry P9 (lowInAt 0 9)=0 ∧
    aligned Q7 (lowInAt 0 7) 1=[0]++Q8 ∧
    EightBulkPhaseThreeTenOneOneProfile.PrefixProfile
      (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) Q7 Q8 P9 (lowInAt 0 7) ∧
    word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowInAt 0 15)=0 ∧
    EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15 ∧
    EightBulkPhaseNineLatePredecessors.PredecessorProfile 0 R P9 P15 0 ∧
    c=exitCarry P7 (lowInAt 0 7) ∧ c≤1 ∧
    Q7=P7++[12,9] ∧ Q8=P8++[5+c,0] ∧
    aligned P7 (lowInAt 0 7) 1=[0]++P8 ∧ P9=V9++[5+c,1] ∧
    exitCarry V9 (lowInAt 0 9)≤1 ∧
    ((c=0 ∧ exitCarry V9 (lowInAt 0 9)=1) ∨ c=1)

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

private theorem branch_zero (j : Nat) (h : 2+4*j=2) : j=0 := by omega

private theorem genuine_crop_and_late
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P Q7 Q8 P9 : List Nat)
    (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4])
    (hrow7 : word 7++R 7=Q7++[14,10,8,10,4,5])
    (hrow8 : word 8++R 8=Q8++[10,1,18,0,9,10,10])
    (hrow9 : word 9++R 9=P9++[2,10,9,10,0,2]) :
    aligned Q7 (lowInAt 0 7) 1=[vPrevAt 0 7]++Q8 ∧
      ∃ P15 : List Nat,
        word 15++R 15=P15++[9,11,4] ∧ exitCarry P15 (lowInAt 0 15)=0 ∧
        EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15 ∧
        EightBulkPhaseNineLatePredecessors.PredecessorProfile 0 R P9 P15 0 := by
  obtain ⟨_P3,P9old,P15,j,_h3,_hc3,_hj,h15,hc15,hlate,hcorrelated,hrec⟩ :=
    EightBulkSixElevenSmallCarryRecurrence.returning_full_six_eleven_small_carry_recurrence
      k R hk h P hroot
  obtain ⟨_O3,_O4,_O5,_O6,O7,O8,_a,_F,_G,_H,I,V,
    _hP3,_ha,_hcO3,_h4,_hcO4,_h5,_hcO5,_h6,h7,_hcO7,hcrop,h8,h9,_hc9,_formulas⟩ := hrec
  have h7time : word 7++R 7=O7++[I,10,8,10,4,5] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  have h7head : O7++[I]=Q7++[14] := by
    have hh : (O7++[I])++[10,8,10,4,5]=(Q7++[14])++[10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7time.symm.trans hrow7
    exact List.append_cancel_right hh
  have hI : I=14 := last_cell_eq O7 Q7 I 14 h7head
  have hO7 : O7=Q7 := List.append_cancel_right (by simpa only [hI] using h7head)
  have h8time : word 8++R 8=O8++[V,1,18,0,9,10,10] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h8
  have h8head : O8++[V]=Q8++[10] := by
    have hh : (O8++[V])++[1,18,0,9,10,10]=(Q8++[10])++[1,18,0,9,10,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h8time.symm.trans hrow8
    exact List.append_cancel_right hh
  have hV : V=10 := last_cell_eq O8 Q8 V 10 h8head
  have hO8 : O8=Q8 := List.append_cancel_right (by simpa only [hV] using h8head)
  have h9time : word 9++R 9=P9old++[2+4*j,10,9,10,0,2] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9
  have h9head : P9old++[2+4*j]=P9++[2] := by
    have hh : (P9old++[2+4*j])++[10,9,10,0,2]=(P9++[2])++[10,9,10,0,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h9time.symm.trans hrow9
    exact List.append_cancel_right hh
  have hj0 : j=0 := branch_zero j (last_cell_eq P9old P9 (2+4*j) 2 h9head)
  have hP9 : P9old=P9 := by
    have hh := h9head
    rw [hj0] at hh
    simp only [Nat.mul_zero,Nat.add_zero] at hh
    exact List.append_cancel_right hh
  have hc : aligned Q7 (lowInAt 0 7) 1=[vPrevAt 0 7]++Q8 := by
    simpa only [hO7,hO8,hI,Nat.reduceAdd,Nat.reduceDiv] using hcrop
  have hcorrelated0 : EightBulkPhaseNineLatePredecessors.PredecessorProfile 0 R P9 P15 0 := by
    simpa only [hj0,hP9] using hcorrelated
  have hc15cut : exitCarry P15 (lowInAt 0 15)=0 := by
    simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hc15
  exact ⟨hc,P15,h15,hc15cut,hlate,hcorrelated0⟩

private theorem nine_predecessor_zero (c : Nat)
    (h : EightBulkPhaseFifteenLatePredecessors.PredecessorOptions 9 c) : c=0 := by
  rcases h with h|h|h|h|h|h <;> omega

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem five_zero_late_impossible
    (X : Nat → List Nat) (R : Nat → List Nat) (N P15 : List Nat)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (X t) (X (t+1)))
    (hrow9 : X 9=N++[5,1,2,10,9,10,0,2])
    (hcN : exitCarry N (lowInAt 0 9)=0)
    (hrow15 : X 15=P15++[9,11,4])
    (hlate : EightBulkPhaseFifteenLatePredecessors.PredecessorProfile 0 R P15) : False := by
  obtain ⟨_P10,_P11,_P12,_P13,_P14,V15,a,b,_ha,_hb,_hba,_hbb,
    _h10,_h11,_h12,_h13,_h14,hX15⟩ :=
    EightBulkPhaseNineFiveOneZeroObstruction.phase9_five_one_zero_profile
      0 X N hsteps hrow9 hcN
  obtain ⟨Q15,_Q16,_Q17,_Q18,_Q19,_Q20,_Q21,s,_h,_g,_f,_e,_d,_a,
    hP15,hoptions,_remaining⟩ := hlate
  have hlast : Q15++[s]=(V15++[10+2*a+b])++[9] := by
    have hh : (Q15++[s])++[9,11,4]=((V15++[10+2*a+b])++[9])++[9,11,4] := by
      simpa only [hP15,List.append_assoc,List.cons_append,List.nil_append] using
        hrow15.symm.trans hX15
    exact List.append_cancel_right hh
  have hs : s=9 := last_cell_eq Q15 (V15++[10+2*a+b]) s 9 hlast
  have hcQ15 : exitCarry Q15 (lowInAt 0 15)=0 :=
    nine_predecessor_zero _ (by simpa only [hs] using hoptions)
  have hrow15nine : X 15=Q15++[9,9,11,4] := by
    simpa only [hP15,hs,List.append_assoc,List.cons_append,List.nil_append] using hrow15
  exact EightBulkPhaseNineFiveOneZeroObstruction.phase9_five_one_zero_impossible
    0 X N Q15 hsteps hrow9 hcN hrow15nine hcQ15

/-- The actual zero-carry fourteen branch has a coupled phase9 alphabet:
the first displayed coefficient5 has carry1; coefficient6 retains both carries. -/
theorem returning_full_fourteen_fourteen_zero_late_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ CorrelatedProfile R Q := by
  obtain ⟨Q,hPsplit,hopening⟩ :=
    EightBulkThirteenFourteenZeroOpeningProfile.returning_full_fourteen_fourteen_zero_profile
      k R hk h P hroot hzero
  have hopeningCopy := hopening
  obtain ⟨_W,_Y,N,Q7,_hW,_hcW,_hY,_hcY,_hN,hcN,_h1,_h2,h3,h7,hcQ7⟩ := hopeningCopy
  have hroot14 : word 0++R 0=(P++[14])++[14,13,6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨_U1,_U2,_T,_Q5,_Q7,Q8,P9,_h1,_hcU1,_hU1,_h2,_hU2,_h3,_hcT,_hT,
    _h5,_hcQ5,_h7,_hcQ7,h8,h9,hcP9,_hinner⟩ :=
    EightBulkFourteenThirteenZeroPredecessors.returning_full_fourteen_thirteen_zero_predecessors
      k R hk h (P++[14]) hroot14
  have hroot6 : word 0++R 0=(P++[14,14,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨hcrop0,P15,h15,hcP15,hlate,hcorrelated⟩ :=
    genuine_crop_and_late k R hk h (P++[14,14,13]) Q7 Q8 P9 hroot6 h7 h8 h9
  have hv : vPrevAt 0 7=0 := rfl
  have hcrop : aligned Q7 (lowInAt 0 7) 1=[0]++Q8 := by
    simpa only [hv] using hcrop0
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have he7 := actual_edge27 k R hk h 7 (by decide)
  have he8 := actual_edge27 k R hk h 8 (by decide)
  have he9 := actual_edge27 k R hk h 9 (by decide)
  have he8cut : Accept (rightFrameAtCut 0 8) (X 8) (X 9) := by
    simpa only [right_frame_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,X] using he8
  have hw8 := existingEightAfterCropWindow8 0 (X 8) (X 9) he8cut
  have hprofile := EightBulkPhaseThreeTenOneOneProfile.phase3_ten_one_one_profile
    X C (fun _ => 9) hW N Q7 Q8 P9 (lowInAt 0 7) (lowInAt 0 8) (highAAt 0 8)
    (lowInAt_le 0 7) (lowInAt_le 0 8) he7.1 he8.1 h3 hcN h7 hcQ7 hcrop h8 hw8 h9
  have hprofileCopy := hprofile
  obtain ⟨_P5,_P6,P7,P8,V9,c,hc,hcb,_h5,_hc5,_h6,_h7,hQ7,hQ8,hA8,hX9,hP9⟩ :=
    hprofileCopy
  have hcV9 : exitCarry V9 (lowInAt 0 9)≤1 :=
    exit_bound V9 (lowInAt 0 9) (lowInAt_le 0 9) (fun a ha => he9.1 a (by
      rw [show word 9++R 9=V9++[5+c,1,2,10,9,10,0,2] from hX9]
      exact List.mem_append_left _ ha))
  have hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (X t) (X (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,X] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 15<27))
  have hoptions : (c=0 ∧ exitCarry V9 (lowInAt 0 9)=1) ∨ c=1 := by
    rcases bit_options c hcb with h0|h1
    · left
      refine ⟨h0,?_⟩
      rcases bit_options (exitCarry V9 (lowInAt 0 9)) hcV9 with he0|he1
      · have hrow95 : X 9=V9++[5,1,2,10,9,10,0,2] := by
          simpa only [h0,Nat.add_zero] using hX9
        exact False.elim (five_zero_late_impossible X R V9 P15 hsteps hrow95 he0 h15 hlate)
      · exact he1
    · exact Or.inr h1
  refine ⟨Q,hPsplit,hopening,N,Q7,Q8,P9,P15,P7,P8,V9,c,
    h3,hcN,h7,hcQ7,h8,h9,?_,hcrop,hprofile,h15,hcP15,hlate,hcorrelated,
    hc,hcb,hQ7,hQ8,hA8,hP9,hcV9,hoptions⟩
  simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hcP9

theorem returning_cap_fourteen_fourteen_zero_late_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ CorrelatedProfile R Q := by
  exact returning_full_fourteen_fourteen_zero_late_profile k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_zero_late_profile
#print axioms returning_cap_fourteen_fourteen_zero_late_profile
end NeutralNineCap.EightBulkThirteenFourteenZeroLateProfile
