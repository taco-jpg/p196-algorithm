import P196.NeutralNineCap.EightBulkCorridorRefinement
import P196.NeutralNineCap.EightBulkThirteenClosing

/-! The actual six-twelve phase5 corridor reaches the forbidden
phase12 suffix. The actual phase7 crop is retained before the corrected phase14 obstruction. -/
namespace NeutralNineCap.EightBulkSixTwelveTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkCorridorRefinement
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem odd_five :
    oddTail [6,12,11,11,6] 0 5=[13,5,4,3,13,10] := by decide
private theorem even_six (c : Nat) (hc : c≤1) :
    evenTail [13,5,4,3,13] c 1 0=[9,9,7,7,5] := by
  have hd : (13+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]
private theorem nine_wire_zero (c : Nat) (hc : c≤1)
    (h : (9+(9+c)/10)/10=0) : c=0 := by omega
private theorem aligned_seven :
    NeutralRunInverse.aligned [9,9,7,7] 0 0=[18,18,14,14] := by decide
private theorem even_eight (c : Nat) (hc : c≤1) :
    evenTail [18,18,14,14,10] c 0 4=[18,14,10,6,5] := by
  have hd : (18+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]
private theorem odd_nine (c : Nat) (hc : c≤1) :
    oddTail [18,14,10,6] c 5=[17+c,10,1,13,10] := by
  have hd : (18+c)/10=1 := by omega
  have hm : (18+c)%10=8+c := by omega
  have hs : 8+c+9=17+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hs]
private theorem even_ten (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [17+c,10,1,13] e 1 0=[9+c,2,5,5] := by
  have hd : (17+c+e)/10=1 := by omega
  have hm : (17+c+1)%10=8+c := by
    have hform : (17+c+1)%10=17+c+1-10 := by omega
    omega
  have hs : 1+(8+c)=9+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hs]
private theorem both_zero (c d : Nat) (hc : c≤1) (hd : d≤1)
    (h : (9+c+d)/10=0) : c=0 ∧ d=0 := by omega
private theorem odd_eleven :
    oddTail [9,2,5] 0 5=[18,4,10,10] := by decide

/-- The actual phase5 suffix[6,12,11,11,6] with its actual incoming0
cannot persist through all physical edges5 through20. -/
theorem phase_five_six_twelve_impossible (r : Nat) (R : Nat → List Nat)
    (P : List Nat)
    (hsource : wordAt r 5++R 5=P++[6,12,11,11,6])
    (hcarry : exitCarry P (lowInAt r 5)=0)
    (hsteps : ∀ t, 5≤t → t≤20 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have hs5 : wordAt r 5++R 5=(P++[6,12,11])++[11,6] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hsource
  obtain ⟨_,_,_,_,Q7,_,_,_,_,_,hQ7,hcQ7,_,_,_⟩ :=
    first_crop_corridor_refined r (R 5) (R 6) (R 7) (R 8) (R 9)
      (R 10) (R 11) (R 12) (R 13) (P++[6,12,11]) hs5 h5 h6 h7 h8 h9
      h10 h11 (hsteps 12 (by decide) (by decide))
  change X 5=P++[6,12,11,11,6] at hsource
  have hw5 := existingCorridorRefinementWindow5 r (X 5) (X 6) h5
  rw [hsource] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P [6,12,11,11,6] (lowInAt r 5) 5
  have hs6 : X 6=P6++[13,5,4,3,13] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [6,12,11,11,6] (exitCarry P (lowInAt r 5)) 5=X 6++[10] at he
    rw [hcarry,odd_five] at he
    have hh : (P6++[13,5,4,3,13])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro a ha
    apply h6.1 a
    change a∈X 6
    rw [hs6]
    exact List.mem_append_left [13,5,4,3,13] ha)
  have hw6 := existingCorridorRefinementWindow6 r (X 6) (X 7) h6
  rw [hs6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [5,4,3,13] 13
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : X 7=P7++[9,9,7,7] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [13,5,4,3,13] c6 1 0=X 7++[5] at he
    rw [even_six c6 hc6] at he
    have hh : (P7++[9,9,7,7])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt r 7) (lowInAt_le r 7) (by
    intro a ha
    apply h7.1 a
    change a∈X 7
    rw [hs7]
    exact List.mem_append_left [9,9,7,7] ha)
  have hp7 : Q7=P7++[9,9] := by
    have he : Q7++[7,7]=(P7++[9,9])++[7,7] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ7.symm.trans hs7
    exact List.append_cancel_right he
  have hc70 : c7=0 := by
    have hq : (9+(9+c7)/10)/10=0 := by
      rw [hp7,exit_append] at hcQ7
      simpa only [exitCarry,c7] using hcQ7
    exact nine_wire_zero c7 hc7 hq
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r
    (R 7) (R 8) (R 9) h7 h8).2.2.2
  change NeutralRunInverse.aligned (X 7) (lowInAt r 7) 0++[10]=
    [vPrevAt r 7]++X 8 at hcrop
  rw [hs7,aligned_append] at hcrop
  change (NeutralRunInverse.aligned P7 (lowInAt r 7) 0++
    NeutralRunInverse.aligned [9,9,7,7] c7 0)++[10]=[vPrevAt r 7]++X 8 at hcrop
  rw [hc70,aligned_seven] at hcrop
  have hex8 : ∃ P8, X 8=P8++[18,18,14,14,10] := by
    cases hp : NeutralRunInverse.aligned P7 (lowInAt r 7) 0 with
    | nil =>
        rw [hp] at hcrop
        have hl := congrArg List.length hcrop
        simp only [X,List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
        omega
    | cons v P8 =>
        rw [hp] at hcrop
        refine ⟨P8,?_⟩
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
  obtain ⟨P8,hs8⟩ := hex8
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8) (by
    intro a ha
    apply h8.1 a
    change a∈X 8
    rw [hs8]
    exact List.mem_append_left [18,18,14,14,10] ha)
  have hw8 := existingCorridorAdvanceWindow8 r (X 8) (X 9) h8
  rw [hs8] at hw8
  obtain ⟨P9,hP9⟩ := even_window_split P8 [18,14,14,10] 18
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hs9 : X 9=P9++[18,14,10,6] := by
    have he := hP9.symm.trans hw8
    change P9++evenTail [18,18,14,14,10] c8 0 4=X 9++[5] at he
    rw [even_eight c8 hc8] at he
    have hh : (P9++[18,14,10,6])++[5]=X 9++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c9 := exitCarry P9 (lowInAt r 9)
  have hc9 : c9≤1 := exit_bound P9 (lowInAt r 9) (lowInAt_le r 9) (by
    intro a ha
    apply h9.1 a
    change a∈X 9
    rw [hs9]
    exact List.mem_append_left [18,14,10,6] ha)
  have hw9 := existingCorridorAdvanceWindow9 r (X 9) (X 10) h9
  rw [hs9] at hw9
  obtain ⟨P10,hP10⟩ := odd_window_split P9 [18,14,10,6] (lowInAt r 9) 5
  have hs10 : X 10=P10++[17+c9,10,1,13] := by
    have he := hP10.symm.trans hw9
    change P10++oddTail [18,14,10,6] c9 5=X 10++[10] at he
    rw [odd_nine c9 hc9] at he
    have hh : (P10++[17+c9,10,1,13])++[10]=X 10++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := exit_bound P10 (lowInAt r 10) (lowInAt_le r 10) (by
    intro a ha
    apply h10.1 a
    change a∈X 10
    rw [hs10]
    exact List.mem_append_left [17+c9,10,1,13] ha)
  have hw10 := existingCorridorMiddleWindow10 r (X 10) (X 11) h10
  rw [hs10] at hw10
  obtain ⟨P11,hP11⟩ := even_window_split P10 [10,1,13] (17+c9)
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hs11 : X 11=P11++[9+c9,2,5] := by
    have he := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [17+c9,10,1,13] c10 1 0=X 11++[5] at he
    rw [even_ten c9 c10 hc9 hc10] at he
    have hh : (P11++[9+c9,2,5])++[5]=X 11++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := exit_bound P11 (lowInAt r 11) (lowInAt_le r 11) (by
    intro a ha
    apply h11.1 a
    change a∈X 11
    rw [hs11]
    exact List.mem_append_left [9+c9,2,5] ha)
  have h10' : Accept (rightFrameAtCut r 10)
      ((P10++[17+c9])++[10,1,13]) (X 11) := by
    change Accept (rightFrameAtCut r 10) (X 10) (X 11) at h10
    rw [hs10] at h10
    simpa only [List.append_assoc,List.singleton_append] using h10
  obtain ⟨_,Q11,b,_,hQ11,hb,_,_⟩ :=
    EightBulkCorridorMiddle.phase10_one_thirteen r (P10++[17+c9]) 10
      (X 11) (X 12) (X 13) (X 14) (X 15) h10'
      h11 (hsteps 12 (by decide) (by decide))
      (hsteps 13 (by decide) (by decide)) (hsteps 14 (by decide) (by decide))
  have hpref11 : (P11++[9+c9])++[2]=Q11++[b] := by
    have he : ((P11++[9+c9])++[2])++[5]=(Q11++[b])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs11.symm.trans hQ11
    exact List.append_cancel_right he
  have hb2 : b=2 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpref11
    simpa only [List.getLastD_concat] using hh.symm
  have hp11 : Q11=P11++[9+c9] := by
    rw [hb2] at hpref11
    exact (List.append_cancel_right hpref11).symm
  have hcQ11 : exitCarry Q11 (lowInAt r 11)=0 := by
    rcases hb with h2|h4|h6
    · exact h2.2
    · exact False.elim ((by decide : (2:Nat)≠4) (hb2.symm.trans h4.1))
    · exact False.elim ((by decide : (2:Nat)≠6) (hb2.symm.trans h6.1))
  have hq11 : (9+c9+c11)/10=0 := by
    rw [hp11,exit_append] at hcQ11
    simpa only [exitCarry,c11] using hcQ11
  obtain ⟨hc90,hc110⟩ := both_zero c9 c11 hc9 hc11 hq11
  have hs11' : X 11=P11++[9,2,5] := by
    simpa only [hc90,Nat.add_zero] using hs11
  have hw11 := existingCorridorMiddleWindow11 r (X 11) (X 12) h11
  rw [hs11'] at hw11
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [9,2,5] (lowInAt r 11) 5
  have hs12 : X 12=P12++[18,4,10] := by
    have he := hP12.symm.trans hw11
    change P12++oddTail [9,2,5] c11 5=X 12++[10] at he
    rw [hc110,odd_eleven] at he
    have hh : (P12++[18,4,10])++[10]=X 12++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact EightBulkThirteenClosing.phase_twelve_eighteen_four_impossible r R P12 hs12
    (fun t ht0 ht1 => hsteps t (Nat.le_trans (by decide : 5≤12) ht0) ht1)

#print axioms phase_five_six_twelve_impossible
end NeutralNineCap.EightBulkSixTwelveTail
