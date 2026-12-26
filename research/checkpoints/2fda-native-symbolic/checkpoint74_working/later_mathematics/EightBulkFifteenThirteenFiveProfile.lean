import P196.NeutralNineCap.EightBulkFifteenThirteenTwoSmallCarry
import P196.NeutralNineCap.EightBulkPhaseThreeTwoSmallFivePredecessor

/-! The original (15,13) return forces the genuine phase9 predecessor5.
The zero original predecessor also forces its same actual phase1 carry1.
All first-row and later crop-prefix correlations are retained. -/
namespace NeutralNineCap.EightBulkFifteenThirteenFiveProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFifteenThirteenTwoSmallCarry

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootProfile (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ Q U1 U2 T Q5 Q7 Q8 P9 : List Nat, ∃ p c : Nat,
    P=Q++[p] ∧ bounded Q ∧ (p=0 ∨ p=9) ∧
    exitCarry P 1=0 ∧ (p=9 → exitCarry Q 1=0) ∧ c≤1 ∧
    word 1++R 1=U1++[first p,10,10,8,3,6,10,10,6,5] ∧ exitCarry U1 0=c ∧
    word 2++R 2=U2++[second p c,1,1,17,6,13,1,1,13,10] ∧
    word 3++R 3=T++[third p c,2,9,14,10,5,2,5,5] ∧ exitCarry T 0=1 ∧
    (p=0 → c=1) ∧
    word 5++R 5=Q5++[14,18,10,3,6,5,2] ∧ exitCarry Q5 0=1 ∧
    word 7++R 7=Q7++[10,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=0 ∧
    aligned Q7 (lowInAt 0 7) 1=[vPrevAt 0 7]++Q8 ∧
    word 8++R 8=Q8++[1,1,18,0,9,10,10] ∧
    word 9++R 9=P9++[2,10,9,10,0,2] ∧
    EightBulkPhaseThreeTwoSmallFivePredecessor.CorrelatedProfile
      (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0)
      Q5 Q7 Q8 P9 (third p c) (lowInAt 0 7)

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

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

private theorem small_exit_zero (a c : Nat) (ha : a≤6) (hc : c≤1) :
    (a+c)/10=0 := Nat.div_eq_of_lt (by omega)

private theorem prefix8_nonempty (Rs Q : List Nat)
    (h : wordAt 0 8++Rs=Q++[1,1,18,0,9,10,10]) : Q≠[] := by
  intro hq
  have hl := congrArg List.length h
  simp only [hq,List.length_append,List.length_cons,List.length_nil,
    wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at hl
  omega

private theorem zero_first_carry_one (p c c4 c5 c6 c7 : Nat) (hp : p=0) (hc : c≤1)
    (h : EightBulkPhaseThreeTwoSmallFivePredecessor.CarryOptions (third p c) c4 c5 c6 c7) :
    c=1 := by
  have hbit : c=0 ∨ c=1 := by omega
  rcases hbit with hc0|hc1
  · rw [hp,hc0] at h
    change EightBulkPhaseThreeTwoSmallFivePredecessor.CarryOptions 5 c4 c5 c6 c7 at h
    rcases h with h3|h4|h6
    · exact False.elim ((by decide : (5:Nat)≠3) h3.1)
    · exact False.elim ((by decide : (5:Nat)≠4) h4.1)
    · exact False.elim ((by decide : (5:Nat)≠6) h6.1)
  · exact hc1

theorem returning_full_fifteen_thirteen_five_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    RootProfile R P := by
  obtain ⟨Q,U1,U2,T,p,c,hPQ,hQb,hp,hPzero,hp9,hc,hX1,hc1,hX2,hX3,ha3,ha6,hTone⟩ :=
    returning_full_fifteen_thirteen_two_small_carry k R hk h P hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have ha : 3≤third p c ∧ third p c≤6 := ⟨ha3,ha6⟩
  have hroot6 : word 0++R 0=(P++[15,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨P3,P9,_P15,j,h3,_hc3,hj,_h15,_hc15,_hlate,hcor,hrec⟩ :=
    EightBulkSixElevenSmallCarryRecurrence.returning_full_six_eleven_small_carry_recurrence
      k R hk h (P++[15,13]) hroot6
  have hsteps : ∀ t, 5≤t → t<9 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 9<27))
  obtain ⟨Q3,Q5,_Q6,Q7,Q8,b,hP3,_hb,hQ3carry,h5,hc5,_h6,h7,hc7,h8⟩ :=
    EightBulkPhaseThreeCarryDigits.phase3_carry_digits 0 R P3 P9 j hj hrec hsteps
  have hsame3 : Q3++[b]=(T++[third p c])++[2] := by
    have hh : (Q3++[b])++[9,14,10,5,2,5,5]=
        ((T++[third p c])++[2])++[9,14,10,5,2,5,5] := by
      have hs : X 3=(Q3++[b])++[9,14,10,5,2,5,5] := by
        simpa only [X,hP3] using h3
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs.symm.trans hX3
    exact List.append_cancel_right hh
  have hb2 : b=2 := last_cell_eq Q3 (T++[third p c]) b 2 hsame3
  have hQ3same : Q3=T++[third p c] := by
    have hh : Q3++[2]=(T++[third p c])++[2] := by simpa only [hb2] using hsame3
    exact List.append_cancel_right hh
  have hcT : exitCarry T 0≤1 := prefix_bound X C (fun _ => 9) hW 3 (by decide)
    T [third p c,2,9,14,10,5,2,5,5] hX3
  have hj0 : j=0 := by
    have hh := hQ3carry
    change exitCarry Q3 0=j at hh
    rw [hQ3same,exit_append] at hh
    change (third p c+exitCarry T 0)/10=j at hh
    exact hh.symm.trans (small_exit_zero (third p c) (exitCarry T 0) ha.2 hcT)
  have hrow5 : X 5=Q5++[14,18,10,3,6,5,2] := by
    simpa only [X,hb2,hj0,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5
  have hcarry5 : exitCarry Q5 (C 5)=1 := by
    change exitCarry Q5 0=1
    change exitCarry Q5 0=b/2 at hc5
    simpa only [hb2,Nat.reduceDiv] using hc5
  have hrow7cut : wordAt 0 7++R 7=Q7++[10,10,8,10,4,5] := by
    simpa only [hb2,hj0,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using h7
  have hcarry7 : exitCarry Q7 (lowInAt 0 7)=0 := by
    simpa only [hb2,Nat.reduceMod] using hc7
  have hrow8cut : wordAt 0 8++R 8=Q8++[1,1,18,0,9,10,10] := by
    simpa only [hb2,hj0,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using h8
  obtain ⟨_O3,_O4,_O5,_O6,O7,O8,_a,_F,_G,_H,I,V,_hP3old,_haold,_hc3old,
    _h4old,_hq4old,_h5old,_hq5old,_h6old,h7old,_hq7old,hcrop7,h8old,h9old,
    _hc9old,_hF,_hG,_hH,_hI,_hV,_hIoptions⟩ := hrec
  have hsame7 : O7++[I]=Q7++[10] := by
    have hh : (O7++[I])++[10,8,10,4,5]=(Q7++[10])++[10,8,10,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h7old.symm.trans hrow7cut
    exact List.append_cancel_right hh
  have hI10 : I=10 := last_cell_eq O7 Q7 I 10 hsame7
  have hO7 : O7=Q7 := by
    rw [hI10] at hsame7
    exact List.append_cancel_right hsame7
  have hsame8 : O8++[V]=Q8++[1] := by
    have hh : (O8++[V])++[1,18,0,9,10,10]=(Q8++[1])++[1,18,0,9,10,10] := by
      simpa only [List.append_assoc,List.singleton_append] using h8old.symm.trans hrow8cut
    exact List.append_cancel_right hh
  have hV1 : V=1 := last_cell_eq O8 Q8 V 1 hsame8
  have hO8 : O8=Q8 := by
    rw [hV1] at hsame8
    exact List.append_cancel_right hsame8
  have hcrop : aligned Q7 (lowInAt 0 7) 1=[vPrevAt 0 7]++Q8 := by
    simpa only [hO7,hO8,hI10,Nat.reduceAdd,Nat.reduceDiv] using hcrop7
  have hrow7 : X 7=Q7++[10,10,8,10,4,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hrow7cut
  have hrow8 : X 8=Q8++[1,1,18,0,9,10,10] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hrow8cut
  have hrow9 : X 9=P9++[2,10,9,10,0,2] := by
    simpa only [X,hj0,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9old
  have hne8 := prefix8_nonempty (R 8) Q8 hrow8cut
  obtain ⟨U9,_U10,_U11,_U12,_U13,_U14,_U15,x,_f,_g,_hv,_i,_z,_s,hP9,
    _hc9,hoptions,_remaining⟩ := hcor
  have hpred : ∃ U x, P9=U++[x] ∧ (x=0 ∨ x=1 ∨ x=5) := by
    refine ⟨U9,x,hP9,?_⟩
    rcases hoptions with ⟨_hjzero,hx⟩|⟨hjone,_hx⟩
    · rcases hx with h0|⟨h1,_hc⟩|h5
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h5)
    · exact False.elim ((by decide : (0:Nat)≠1) (hj0.symm.trans hjone))
  have e7 := hsteps 7 (by decide) (by decide)
  have e8 := hsteps 8 (by decide) (by decide)
  have hb7 : bounded (X 7) := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using e7.1
  have hb8 : bounded (X 8) := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using e8.1
  have hw8 := existingEightAfterCropWindow8 0 (wordAt 0 8++R 8) (wordAt 0 9++R 9) e8
  have hw8' : window (X 8) (lowInAt 0 8) 0
      [4+exitCarry (X 8) (lowInAt 0 8)] [highAAt 0 8] []=X 9++[5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hw8

  have hprofile :=
    EightBulkPhaseThreeTwoSmallFivePredecessor.phase3_two_small_predecessor_five
      X C (fun _ => 9) hW T Q5 Q7 Q8 P9 (third p c)
      (lowInAt 0 7) (lowInAt 0 8) (highAAt 0 8) (vPrevAt 0 7)
      ha.1 ha.2 (lowInAt_le 0 7) (lowInAt_le 0 8) hb7 hb8
      hX3 hTone hrow5 hcarry5 hrow7 hcrop hrow8 hne8 hw8' hrow9 hpred
  have hp0 : p=0 → c=1 := by
    intro hpzero
    obtain ⟨V4,V5,V6,V7,_W8,_W9,_hv4,_hv5,_hs5,_hv6,_hs7,_hs8,_hs9,hoptions⟩ := hprofile
    exact zero_first_carry_one p c (exitCarry V4 (C 4)) (exitCarry V5 (C 5))
      (exitCarry V6 (C 6)) (exitCarry V7 (lowInAt 0 7)) hpzero hc hoptions
  exact ⟨Q,U1,U2,T,Q5,Q7,Q8,P9,p,c,hPQ,hQb,hp,hPzero,hp9,hc,hX1,hc1,hX2,hX3,
    hTone,hp0,hrow5,hcarry5,hrow7,hcarry7,hcrop,hrow8,hrow9,hprofile⟩

theorem returning_cap_fifteen_thirteen_five_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    RootProfile R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[15,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fifteen_thirteen_five_profile k R hk h (word 0++P) hfull

#print axioms returning_full_fifteen_thirteen_five_profile
#print axioms returning_cap_fifteen_thirteen_five_profile
end NeutralNineCap.EightBulkFifteenThirteenFiveProfile
