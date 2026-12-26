import P196.NeutralNineCap.EightBulkPhaseFiveOneTwoPrecursor
import P196.NeutralNineCap.EightBulkTwelveOnePrefixProfile
import P196.NeutralNineCap.EightBulkSixteenTwelveOpening
import P196.NeutralNineCap.EightBulkCropPredecessor

/-! The original [16,12,1,4] return has predecessor1 or2.
The same actual opening prefixes force phase5 [1,2] with prefix exit1,
contradicting its original phase4 precursor. No independent cap or
changed period is introduced. -/
namespace NeutralNineCap.EightBulkSixteenTwelveTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem fifth_small_image (d c : Nat)
    (hd : 1≤d ∧ d≤3) (hc : c≤1) :
    oddTail [d,2] c 5=[2*d+c,4,10] := by
  have hq : (d+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (d+c)%10=d+c := Nat.mod_eq_of_lt (by omega)
  have hm' : d%10=d := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem sixth_small_image (T c : Nat) (hT : T≤7) (hc : c≤1) :
    evenTail [T,4] c 1 0=[4+T,5] := by
  have hq : (T+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : T%10=T := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm]

/-- The actual first crop selects the phase5 value1 and its real
incoming carry1 among the three small predecessors of terminal2. -/
private theorem phase5_small_one_two
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (d : Nat)
    (hd : 1≤d ∧ d≤3)
    (hsource : wordAt r 5++R 5=P++[d,2])
    (hsteps : ∀ t, 5≤t → t≤10 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    d=1 ∧ exitCarry P (lowInAt r 5)=1 := by
  have e5 := hsteps 5 (by decide) (by decide)
  have e6 := hsteps 6 (by decide) (by decide)
  let c5 := exitCarry P (lowInAt r 5)
  have hc5 : c5≤1 := exit_bound P (lowInAt r 5) (lowInAt_le r 5) (by
    intro z hz
    apply e5.1 z
    rw [hsource]
    exact List.mem_append_left _ hz)
  let T := 2*d+c5
  have hT : T≤7 := by dsimp only [T]; omega
  obtain ⟨P6,hw5⟩ := odd_window_split P [d,2] (lowInAt r 5) 5
  have h6 : wordAt r 6++R 6=P6++[T,4] := by
    have hh := hw5.symm.trans (by
      simpa only [hsource] using existingCorridorRefinementWindow5 r _ _ e5)
    change P6++oddTail [d,2] c5 5=(wordAt r 6++R 6)++[10] at hh
    rw [fifth_small_image d c5 hd hc5] at hh
    have hh' : (P6++[T,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro z hz
    apply e6.1 z
    rw [h6]
    exact List.mem_append_left _ hz)
  obtain ⟨P7,hw6⟩ := even_window_split P6 [4] T
    (lowInAt r 6) 1 0 (highAAt r 6)
  have h7 : wordAt r 7++R 7=P7++[4+T] := by
    have hh := hw6.symm.trans (by
      simpa only [h6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ e6)
    change P7++evenTail [T,4] c6 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [sixth_small_image T c6 hT hc6] at hh
    have hh' : (P7++[4+T])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using hh
    exact (List.append_cancel_right hh').symm
  have hcrop := EightBulkCropPredecessor.first_crop_source_terminal r
    (R 7) (R 8) (R 9) (R 10) (R 11) P7 (4+T) h7
    (hsteps 7 (by decide) (by decide))
    (hsteps 8 (by decide) (by decide))
    (hsteps 9 (by decide) (by decide))
    (hsteps 10 (by decide) (by decide))
  have hopts : 4+T=0 ∨ 4+T=2 ∨ 4+T=5 ∨ 4+T=7 := by
    rcases hcrop with h0|h2|h5|h7 <;> omega
  change d=1 ∧ c5=1
  dsimp only [T] at hopts
  omega

private theorem zero_image (s c : Nat) (hs : s=1 ∨ s=2) (hc : c≤1) :
    evenTail [s,16,12,1,4] c 1 0=[7+s,10,4,5,5] := by
  have hq : (s+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem one_image (F c : Nat) (hq : (F+c)/10=0) :
    oddTail [F,10,4,5] c 5=
      [(F+c)%10+(F+1)%10,0,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem two_image (A c : Nat) (hA : A≤18) (hc : c≤1) :
    evenTail [A,0,9,10] c 1 0=[(A+c)/10+A%10,10,0,2] := by
  have hq : (A+c)/10≤1 := by omega
  have hd : ((A+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((A+c)/10)%10=(A+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem phase_three_head_bound (A c : Nat) (hA : A≤18) (hc : c≤1) :
    (A+c)/10+A%10≤10 := by
  have hq : (A+c)/10≤1 := by omega
  have hm : A%10≤9 := by omega
  omega

private theorem three_image (B c : Nat) (hq : (B+c)/10=1) :
    oddTail [B,10,0] c 2=
      [(B+c)%10+(B+1)%10,1,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem phase_four_head_bound (B c K : Nat)
    (hB : B=9 ∨ B=10) (hc : c≤1)
    (hq : (B+c)/10=1)
    (hK : K=(B+c)%10+(B+1)%10) : K≤2 := by
  rcases hB with h9|h10 <;> omega

private theorem fourth_small_image (K c : Nat)
    (hK : K≤2) (hc : c≤1) :
    evenTail [K,1,1] c 0 4=[1+K,2,5] := by
  have hq : (K+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : K%10=K := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm]

private theorem phase_three_head_options (B c : Nat)
    (hB : B≤10) (hc : c≤1) (hq : (B+c)/10=1) :
    B=9 ∨ B=10 := by omega

private theorem phase_five_head_bounds (K : Nat) (hK : K≤2) :
    1≤1+K ∧ 1+K≤3 := by omega

private theorem opening_one_or_two_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat) (hs : s=1 ∨ s=2)
    (hroot : word 0++R 0=P++[s,16,12,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  have hshort : word 0++R 0=(P++[s])++[16,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hprofile := EightBulkTwelveOnePrefixProfile.returning_full_twelve_one_prefix_profile
    k R hk h (P++[s]) 16 hshort
  obtain ⟨Q1,Q3,hQ1,hQ1carry,hQ3,hQ3carry⟩ :
      ∃ Q1 Q3, X 1=Q1++[10,4,5] ∧ exitCarry Q1 (C 1)=0 ∧
        X 3=Q3++[10,0] ∧ exitCarry Q3 (C 3)=1 := by
    unfold EightBulkTwelveOnePrefixProfile.PrefixProfile at hprofile
    rcases hprofile with ⟨_,hp⟩|⟨hf,_⟩|⟨hf,_⟩
    · exact hp
    · omega
    · omega
  have h0 : X 0=P++[s,16,12,1,4] := hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [h0]
    exact List.mem_append_left _ hz)
  let F := 7+s
  obtain ⟨P1,hw0⟩ := even_window_split P [16,12,1,4] s (C 0) 1 0 9
  have h1 : X 1=P1++[F,10,4,5] := by
    have hh := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [s,16,12,1,4] c0 1 0=X 1++[5] at hh
    rw [zero_image s c0 hs hc0] at hh
    have hh' : (P1++[F,10,4,5])++[5]=X 1++[5] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ1eq : Q1=P1++[F] := by
    have hh : Q1++[10,4,5]=(P1++[F])++[10,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hq1 : (F+c1)/10=0 := by
    rw [hQ1eq,exit_append] at hQ1carry
    exact hQ1carry
  let A := (F+c1)%10+(F+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [F,10,4,5] (C 1) 5
  have h2 : X 2=P2++[A,0,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [F,10,4,5] c1 5=X 2++[10] at hh
    rw [one_image F c1 hq1] at hh
    have hh' : (P2++[A,0,9,10])++[10]=X 2++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hA : A≤18 := hW.source_bounded 2 (by decide) A (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left _ hz)
  let B := (A+c2)/10+A%10
  have hB10 : B≤10 := phase_three_head_bound A c2 hA hc2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [0,9,10] A (C 2) 1 0 9
  have h3 : X 3=P3++[B,10,0] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [A,0,9,10] c2 1 0=X 3++[2] at hh
    rw [two_image A c2 hA hc2] at hh
    have hh' : (P3++[B,10,0])++[2]=X 3++[2] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ3eq : Q3=P3++[B] := by
    have hh : Q3++[10,0]=(P3++[B])++[10,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro z hz
    apply hW.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left _ hz)
  have hcarry3 : (B+c3)/10=1 := by
    rw [hQ3eq,exit_append] at hQ3carry
    exact hQ3carry
  have hB : B=9 ∨ B=10 := phase_three_head_options B c3 hB10 hc3 hcarry3
  let K := (B+c3)%10+(B+1)%10
  have hK : K≤2 := phase_four_head_bound B c3 K hB hc3 hcarry3 rfl
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [B,10,0] (C 3) 2
  have h4 : X 4=P4++[K,1,1] := by
    have hh := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [B,10,0] c3 2=X 4++[4] at hh
    rw [three_image B c3 hcarry3] at hh
    have hh' : (P4++[K,1,1])++[4]=X 4++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left _ hz)
  obtain ⟨P5,hw4⟩ := even_window_split P4 [1,1] K (C 4) 0 4 9
  have h5 : X 5=P5++[1+K,2] := by
    have hh := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,1,1] c4 0 4=X 5++[5] at hh
    rw [fourth_small_image K c4 hK hc4] at hh
    have hh' : (P5++[1+K,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hsteps : ∀ t, 4≤t → t≤12 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _htlo hthi
    simpa only [wordAt_time,right_frame_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  have hs5 : wordAt 0 5++R 5=P5++[1+K,2] := by
    change X 5=P5++[1+K,2]
    exact h5
  have hsmall := phase5_small_one_two 0 R P5 (1+K)
    (phase_five_head_bounds K hK) hs5 (by
    intro t hlo hhi
    exact hsteps t (by omega) (by omega))
  have hK0 : K=0 := Nat.add_left_cancel (show 1+K=1+0 from hsmall.1)
  have hs5' : wordAt 0 5++R 5=P5++[1,2] := by
    simpa only [hK0,Nat.add_zero] using hs5
  exact EightBulkPhaseFiveOneTwoPrecursor.phase5_one_two_impossible
    0 R P5 hs5' hsmall.2 hsteps

/-- Every full original [16,12,1,4] suffix has an actual predecessor
supplied by the retained collar; both possible predecessors are excluded. -/
theorem returning_full_not_sixteen_twelve_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[16,12,1,4]) : False := by
  have hne : P0≠[] := by
    intro hnil
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by rfl
    simp only [hnil,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P0 with hnil|⟨P,s,hP⟩
  · exact False.elim (hne hnil)
  · rw [List.concat_eq_append] at hP
    have hs0 : word 0++R 0=P++[s,16,12,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hs := EightBulkSixteenTwelveOpening.returning_full_sixteen_twelve_predecessor_one_or_two
      k R hk h P s hs0
    exact opening_one_or_two_impossible k R hk h P s hs hs0

theorem returning_cap_not_sixteen_twelve_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[16,12,1,4]) : False := by
  apply returning_full_not_sixteen_twelve_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_sixteen_twelve_tail
#print axioms returning_cap_not_sixteen_twelve_tail
end NeutralNineCap.EightBulkSixteenTwelveTail
