import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixteenPredecessors
import P196.NeutralNineCap.EightBulkTenPhaseTwo

/-! The actual root16 corridor is inconsistent through the first physical
crop and its later correlated prefix exit. Every carry belongs to the
displayed complete row. No width or repeated-row premise is added. -/
namespace NeutralNineCap.EightBulkSixteenTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkCorridorRefinement

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingSixteenSmallSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.phase_seven_small_predecessor_impossible))

private theorem odd_five_nines :
    oddTail [9,9,16,11,6] 0 5=[9,9,13,3,13,10] := by
  rfl

private theorem even_six_nines (c : Nat) (hc : c≤1) :
    evenTail [9,9,13,3,13] c 1 0=[(9+c)%10,3+c,7,7,5] := by
  rcases (show c=0 ∨ c=1 from by omega) with rfl|rfl <;> rfl

private theorem aligned_nine_three (c : Nat) (hc : c≤1) :
    NeutralRunInverse.aligned [9,3,7,7] c 0=
      [9+(9+c)%10,6+c,14,14] := by
  rcases (show c=0 ∨ c=1 from by omega) with rfl|rfl <;> rfl

private theorem even_eight_eighteen (c : Nat) (hc : c≤1) :
    evenTail [18,6,14,14,10] c 0 4=[15,11,10,6,5] := by
  rcases (show c=0 ∨ c=1 from by omega) with rfl|rfl <;> rfl

private theorem even_eight_nine (c : Nat) (hc : c≤1) :
    evenTail [9,7,14,14,10] c 0 4=[16+c,12,10,6,5] := by
  rcases (show c=0 ∨ c=1 from by omega) with rfl|rfl <;> rfl

private theorem correlated_zero (a b x e : Nat)
    (ha : a=6 ∨ a=7) (hab : a=b)
    (h : ((b=5 ∨ b=14) ∧ x=10 ∧ e=0) ∨
      ((b=6 ∨ b=15) ∧ x=11 ∧ e=0) ∨
      ((b=7 ∨ b=16) ∧ x=12 ∧ e=0) ∨
      (b=18 ∧ x=14 ∧ e=1)) : e=0 := by
  rcases h with h|h|h|h <;> omega

private theorem large_exit_impossible (b c : Nat)
    (hb : 10≤b) (h : (b+c)/10=0) : False := by
  omega

private theorem phase_eight_large_prefix_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (v a : Nat)
    (hpair : (v=18 ∧ a=6) ∨ (v=9 ∧ a=7))
    (hroot : wordAt r 8++R 8=P++[v,a,14,14,10])
    (hsteps : ∀ t, 8≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h8 := hsteps 8 (by decide) (by decide)
  let c := exitCarry P (lowInAt r 8)
  have hc : c≤1 := exit_bound P (lowInAt r 8) (lowInAt_le r 8) (by
    intro z hz
    apply h8.1 z
    rw [hroot]
    exact List.mem_append_left [v,a,14,14,10] hz)
  let B := if a=6 then 15 else 16+c
  let x0 := if a=6 then 11 else 12
  have hB : 10≤B := by
    dsimp only [B]
    split <;> omega
  have hf : evenTail [v,a,14,14,10] c 0 4=[B,x0,10,6,5] := by
    rcases hpair with ⟨hv,ha⟩|⟨hv,ha⟩
    · simpa [B,x0,hv,ha] using even_eight_eighteen c hc
    · simpa [B,x0,hv,ha] using even_eight_nine c hc
  have hw8 := existingCorridorAdvanceWindow8 r
    (wordAt r 8++R 8) (wordAt r 9++R 9) h8
  rw [hroot] at hw8
  obtain ⟨P9,hP9⟩ := even_window_split P [a,14,14,10] v
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hs9 : wordAt r 9++R 9=P9++[B,x0,10,6] := by
    have he := hP9.symm.trans hw8
    change P9++evenTail [v,a,14,14,10] c 0 4=
      (wordAt r 9++R 9)++[5] at he
    rw [hf] at he
    have hh : (P9++[B,x0,10,6])++[5]=(wordAt r 9++R 9)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hshort : wordAt r 8++R 8=(P++[v,a])++[14,14,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q8,b,Q9,x,hs8,hQ9,hopts⟩ :=
    phase8_double_fourteen_predecessor r (R 8) (R 9) (R 10) (R 11)
      (R 12) (R 13) (R 14) (R 15) (P++[v,a]) hshort h8
      (hsteps 9 (by decide) (by decide)) (hsteps 10 (by decide) (by decide))
      (hsteps 11 (by decide) (by decide)) (hsteps 12 (by decide) (by decide))
      (hsteps 13 (by decide) (by decide)) (hsteps 14 (by decide) (by decide))
  have hab : a=b := by
    have he : ((P++[v])++[a])++[14,14,10]=(Q8++[b])++[14,14,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot.symm.trans hs8
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have ha : a=6 ∨ a=7 := by
    rcases hpair with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hcarry : exitCarry Q9 (lowInAt r 9)=0 :=
    correlated_zero a b x (exitCarry Q9 (lowInAt r 9)) ha hab hopts
  have hxx : x0=x := by
    have he : ((P9++[B])++[x0])++[10,6]=(Q9++[x])++[10,6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs9.symm.trans hQ9
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hpref : Q9=P9++[B] := by
    have he : Q9++[x,10,6]=(P9++[B])++[x,10,6] := by
      simpa only [hxx,List.append_assoc,List.singleton_append] using hQ9.symm.trans hs9
    exact List.append_cancel_right he
  have hq : (B+exitCarry P9 (lowInAt r 9))/10=0 := by
    rw [hpref,exit_append] at hcarry
    simpa only [exitCarry] using hcarry
  exact large_exit_impossible B (exitCarry P9 (lowInAt r 9)) hB hq

/-- The actual double-nine phase5 corridor cannot reach phase15.
The physical crop at7 and the same phase9 prefix exit are retained. -/
theorem phase_five_double_nine_sixteen_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 5++R 5=P++[9,9,16,11,6])
    (hc0 : exitCarry P (lowInAt r 5)=0)
    (hsteps : ∀ t, 5≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have hw5 := existingCorridorRefinementWindow5 r
    (wordAt r 5++R 5) (wordAt r 6++R 6) h5
  rw [hroot] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P [9,9,16,11,6] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[9,9,13,3,13] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [9,9,16,11,6] (exitCarry P (lowInAt r 5)) 5=
      (wordAt r 6++R 6)++[10] at he
    rw [hc0,odd_five_nines] at he
    have hh : (P6++[9,9,13,3,13])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro z hz
    apply h6.1 z
    rw [hs6]
    exact List.mem_append_left [9,9,13,3,13] hz)
  have hw6 := existingCorridorRefinementWindow6 r
    (wordAt r 6++R 6) (wordAt r 7++R 7) h6
  rw [hs6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [9,13,3,13] 9
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[(9+c6)%10,3+c6,7,7] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [9,9,13,3,13] c6 1 0=
      (wordAt r 7++R 7)++[5] at he
    rw [even_six_nines c6 hc6] at he
    have hh : (P7++[(9+c6)%10,3+c6,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hc60 : c6=0 := by
    by_cases hz : c6=0
    · exact hz
    · have hc61 : c6=1 := by omega
      have hsmall : wordAt r 7++R 7=(P7++[0])++[4,7,7] := by
        simpa only [hc61,Nat.reduceAdd,Nat.reduceMod,
          List.append_assoc,List.singleton_append] using hs7
      exact False.elim (existingSixteenSmallSeven r R (P7++[0]) 4
        (by decide) (by decide) hsmall (fun t htlo hthi => hsteps t (by omega) hthi))
  have hs7' : wordAt r 7++R 7=P7++[9,3,7,7] := by
    simpa only [hc60,Nat.reduceAdd,Nat.reduceMod] using hs7
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt r 7) (lowInAt_le r 7) (by
    intro z hz
    apply h7.1 z
    rw [hs7']
    exact List.mem_append_left [9,3,7,7] hz)
  have ho := EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) h7 h8
  have hcrop := ho.2.2.2
  rw [hs7',aligned_append] at hcrop
  have hr : exitCarry [9,3,7,7].reverse 0=0 := by rfl
  rw [hr,aligned_nine_three c7 hc7] at hcrop
  cases hw : NeutralRunInverse.aligned P7 (lowInAt r 7) 0 with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
      omega
  | cons v Q8 =>
      rw [hw] at hcrop
      have hs8 : wordAt r 8++R 8=Q8++[9+(9+c7)%10,6+c7,14,14,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
      have hpairs :
          (9+(9+c7)%10=18 ∧ 6+c7=6) ∨
          (9+(9+c7)%10=9 ∧ 6+c7=7) := by
        rcases (show c7=0 ∨ c7=1 from by omega) with h0|h1
        · left
          simp only [h0,Nat.reduceAdd,Nat.reduceMod,and_self]
        · right
          simp only [h1,Nat.reduceAdd,Nat.reduceMod,and_self]
      exact phase_eight_large_prefix_impossible r R Q8 (9+(9+c7)%10) (6+c7)
        hpairs hs8 (fun t htlo hthi => hsteps t (by omega) hthi)

/-- The bulk supplies the two predecessors required by the exact root16
corridor, including when the cap itself is shorter than that suffix. -/
theorem returning_full_not_sixteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[16,9,0,1,1,4]) : False := by
  have hPlen : 2≤P.length := by
    have hl := congrArg List.length hroot
    have hw : (word 0).length=8 := by decide
    simp only [List.length_append,List.length_cons,List.length_nil,hw] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,a,hP⟩
  · simp only [hz,List.length_nil] at hPlen
    omega
  · rw [List.concat_eq_append] at hP
    have hQne : Q≠[] := by
      intro hz
      simp only [hP,hz,List.length_append,List.length_cons,List.length_nil] at hPlen
      omega
    rcases List.eq_nil_or_concat Q with hz|⟨T,z,hQ⟩
    · exact False.elim (hQne hz)
    · rw [List.concat_eq_append] at hQ
      have hs0 : word 0++R 0=T++[z,a,16,9,0,1,1,4] := by
        simpa only [hP,hQ,List.append_assoc,List.singleton_append] using hroot
      obtain ⟨P5,hs5,hc5⟩ :=
        EightBulkSixteenPredecessors.returning_full_sixteen_second_corridor
          k R hk h T z a hs0
      apply phase_five_double_nine_sixteen_impossible 0 R P5 hs5 hc5
      intro t _htlo hthi
      have he := existingCorridorMiddleEdge k R hk h t (by omega)
      simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,Nat.zero_mod,
        Nat.add_zero] using he

/-- Free-cap form; the original full collar is retained in the prefix. -/
theorem returning_cap_not_sixteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[16,9,0,1,1,4]) : False := by
  apply returning_full_not_sixteen_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms phase_five_double_nine_sixteen_impossible
#print axioms returning_full_not_sixteen_tail
#print axioms returning_cap_not_sixteen_tail
end NeutralNineCap.EightBulkSixteenTail
