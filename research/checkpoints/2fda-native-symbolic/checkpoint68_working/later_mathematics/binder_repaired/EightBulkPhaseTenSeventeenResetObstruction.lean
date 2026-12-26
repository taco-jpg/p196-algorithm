import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! Two actual zero-prefix resets exclude the phase10 suffix
[17,0,1,1,4]. The proof retains the genuine coefficient immediately
before17 and identifies both later prefixes by exact cancellation. -/
namespace NeutralNineCap.EightBulkPhaseTenSeventeenResetObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private theorem short_length_impossible (n : Nat) (h : 8+n=5) : False := by omega

private theorem prefix_nonempty (r : Nat) (R P : List Nat)
    (h : wordAt r 10++R=P++[17,0,1,1,4]) : P≠[] := by
  intro hp
  have he : wordAt r 10++R=[17,0,1,1,4] := by
    simpa only [hp,List.nil_append] using h
  have hl := congrArg List.length he
  have hh : 8+R.length=5 := by
    simpa only [List.length_append,wordAt_length,List.length_cons,
      List.length_nil,Nat.reduceAdd] using hl
  exact short_length_impossible R.length hh

private theorem image10 (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,17,0,1,1,4] c 1 0=
      [7+(f+c)/10+(f+1)%10,8,1,2,5,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : (17+(f+c)/10)/10=1 := by omega
  have hm : (17+(f+c)/10)%10=7+(f+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem seven_lower (q s : Nat) : 7≤7+q+s := by omega

private theorem image11 (g c : Nat) (hzero : (g+c)/10=0) :
    oddTail [g,8,1,2,5] c 5=[2*g+c,16,2,4,10,10] := by
  have hlt : g+c<10 := by omega
  have hg : g<10 := by omega
  have hm : (g+c)%10=g+c := Nat.mod_eq_of_lt hlt
  have hgm : g%10=g := Nat.mod_eq_of_lt hg
  have hs : g+c+g=2*g+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm,hgm,hs]

private theorem doubled_bounds (g c : Nat) (hg : 7≤g) (hc : c≤1)
    (hzero : (g+c)/10=0) : 14≤2*g+c ∧ 2*g+c≤18 := by
  have hlt : g+c<10 := by omega
  omega

private theorem image12 (h c : Nat) (hlo : 14≤h) (hhi : h≤18) (hc : c≤1) :
    evenTail [h,16,2,4,10] c 1 0=[h-2,9,6,5,2] := by
  have hd : (h+c)/10=1 := by omega
  have hm : (h+1)%10=h-9 := by omega
  have hs : 7+(h-9)=h-2 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hs]

private theorem large_reset_impossible (h c : Nat) (hlo : 14≤h)
    (hzero : (h-2+c)/10=0) : False := by omega

/-- The actual phase10 suffix and two subsequent zero-prefix carries
are incompatible, uniformly over every cut and every prefix width. -/
theorem phase10_seventeen_two_resets_impossible
    (r : Nat) (R : Nat → List Nat) (P10 P11 P13 : List Nat)
    (hroot : wordAt r 10++R 10=P10++[17,0,1,1,4])
    (hrow11 : wordAt r 11++R 11=P11++[8,1,2,5])
    (hzero11 : exitCarry P11 (lowInAt r 11)=0)
    (hrow13 : wordAt r 13++R 13=P13++[9,6,5])
    (hzero13 : exitCarry P13 (lowInAt r 13)=0)
    (hsteps : ∀ t, 10≤t → t<13 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have hPne : P10≠[] := prefix_nonempty r (R 10) P10 hroot
  rcases List.eq_nil_or_concat P10 with hp0|⟨Q10,f,hP⟩
  · exact hPne hp0
  · rw [List.concat_eq_append] at hP
    have hX10 : wordAt r 10++R 10=Q10++[f,17,0,1,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have h10' : Accept (rightFrameAtCut r 10) (Q10++[f,17,0,1,1,4])
        (wordAt r 11++R 11) := by
      rw [←hX10]
      exact h10
    have hf : f≤18 := h10'.1 f (by simp)
    let c10 := exitCarry Q10 (lowInAt r 10)
    have hc10 : c10≤1 := prefix_bound r 10 Q10 [f,17,0,1,1,4]
      (wordAt r 11++R 11) h10'
    let G := 7+(f+c10)/10+(f+1)%10
    have hG : 7≤G := seven_lower ((f+c10)/10) ((f+1)%10)
    have hw10 := existingCorridorMiddleWindow10 r (Q10++[f,17,0,1,1,4])
      (wordAt r 11++R 11) h10'
    obtain ⟨Q11,hQ11⟩ := even_window_split Q10 [17,0,1,1,4] f
      (lowInAt r 10) 1 0 (highAAt r 10)
    have hX11 : wordAt r 11++R 11=Q11++[G,8,1,2,5] := by
      have hh := hQ11.symm.trans (by simpa only [Nat.zero_add] using hw10)
      change Q11++evenTail [f,17,0,1,1,4] c10 1 0=(wordAt r 11++R 11)++[5] at hh
      rw [image10 f c10 hf hc10] at hh
      have he : (Q11++[G,8,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
        simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame11 : (Q11++[G])++[8,1,2,5]=P11++[8,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX11.symm.trans hrow11
    have hprefix11 : Q11++[G]=P11 := List.append_cancel_right hsame11
    have h11' : Accept (rightFrameAtCut r 11) (Q11++[G,8,1,2,5])
        (wordAt r 12++R 12) := by
      rw [←hX11]
      exact h11
    let c11 := exitCarry Q11 (lowInAt r 11)
    have hc11 : c11≤1 := prefix_bound r 11 Q11 [G,8,1,2,5]
      (wordAt r 12++R 12) h11'
    have hq11 : (G+c11)/10=0 := by
      have hh := hzero11
      rw [←hprefix11] at hh
      simpa only [exit_append,exitCarry,c11] using hh
    let H := 2*G+c11
    have hH : 14≤H ∧ H≤18 := doubled_bounds G c11 hG hc11 hq11
    have hw11 := existingCorridorMiddleWindow11 r (Q11++[G,8,1,2,5])
      (wordAt r 12++R 12) h11'
    obtain ⟨Q12,hQ12⟩ := odd_window_split Q11 [G,8,1,2,5] (lowInAt r 11) 5
    have hX12 : wordAt r 12++R 12=Q12++[H,16,2,4,10] := by
      have hh := hQ12.symm.trans hw11
      change Q12++oddTail [G,8,1,2,5] c11 5=(wordAt r 12++R 12)++[10] at hh
      rw [image11 G c11 hq11] at hh
      have he : (Q12++[H,16,2,4,10])++[10]=(wordAt r 12++R 12)++[10] := by
        simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h12' : Accept (rightFrameAtCut r 12) (Q12++[H,16,2,4,10])
        (wordAt r 13++R 13) := by
      rw [←hX12]
      exact h12
    let c12 := exitCarry Q12 (lowInAt r 12)
    have hc12 : c12≤1 := prefix_bound r 12 Q12 [H,16,2,4,10]
      (wordAt r 13++R 13) h12'
    have hw12 := existingCorridorMiddleWindow12 r (Q12++[H,16,2,4,10])
      (wordAt r 13++R 13) h12'
    obtain ⟨Q13,hQ13⟩ := even_window_split Q12 [16,2,4,10] H
      (lowInAt r 12) 1 0 (highAAt r 12)
    have hX13 : wordAt r 13++R 13=Q13++[H-2,9,6,5] := by
      have hh := hQ13.symm.trans (by simpa only [Nat.zero_add] using hw12)
      change Q13++evenTail [H,16,2,4,10] c12 1 0=(wordAt r 13++R 13)++[2] at hh
      rw [image12 H c12 hH.1 hH.2 hc12] at hh
      have he : (Q13++[H-2,9,6,5])++[2]=(wordAt r 13++R 13)++[2] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame13 : (Q13++[H-2])++[9,6,5]=P13++[9,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX13.symm.trans hrow13
    have hprefix13 : Q13++[H-2]=P13 := List.append_cancel_right hsame13
    have hq13 : (H-2+exitCarry Q13 (lowInAt r 13))/10=0 := by
      have hh := hzero13
      rw [←hprefix13] at hh
      simpa only [exit_append,exitCarry] using hh
    exact large_reset_impossible H (exitCarry Q13 (lowInAt r 13)) hH.1 hq13

#print axioms phase10_seventeen_two_resets_impossible
end NeutralNineCap.EightBulkPhaseTenSeventeenResetObstruction
