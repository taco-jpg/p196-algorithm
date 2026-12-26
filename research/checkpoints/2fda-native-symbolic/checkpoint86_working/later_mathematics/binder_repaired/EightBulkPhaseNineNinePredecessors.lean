import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! Two actual prefix carries1 force a high genuine predecessor of
the phase9 [9,9,10,0,2] branch. The arbitrary cut and prefix width remain
unrestricted, and every later prefix is identified by suffix cancellation. -/
namespace NeutralNineCap.EightBulkPhaseNineNinePredecessors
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
    (h : wordAt r 9++R=P++[9,9,10,0,2]) : P≠[] := by
  intro hp
  have he : wordAt r 9++R=[9,9,10,0,2] := by
    simpa only [hp,List.nil_append] using h
  have hl := congrArg List.length he
  have hh : 8+R.length=5 := by
    simpa only [List.length_append,wordAt_length,List.length_cons,
      List.length_nil,Nat.reduceAdd] using hl
  exact short_length_impossible R.length hh

private theorem image9 (d c : Nat) (hone : (d+c)/10=1) :
    oddTail [d,9,9,10,0,2] c 5=
      [(d+c)%10+(d+1)%10,0,0,1,1,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hone]

private theorem image10 (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,0,0,1,1,4] c 1 0=
      [(f+c)/10+f%10,0,1,2,5,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : ((f+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((f+c)/10)%10=(f+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_upper (f c : Nat) (hf : f≤18) (hc : c≤1) :
    (f+c)/10+f%10≤10 := by omega

private theorem image11 (g c : Nat) (hone : (g+c)/10=1) :
    oddTail [g,0,1,2,5] c 5=
      [(g+c)%10+g%10,1,2,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hone]

private theorem image12 (h c : Nat) (hh : h≤18) (hc : c≤1) :
    evenTail [h,1,2,4,10] c 1 0=
      [1+(h+c)/10+h%10,3,6,5,2] := by
  have hq : (h+c)/10≤1 := by omega
  have hd : (1+(h+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(h+c)/10)%10=1+(h+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem carry_one_lower (i c : Nat) (hc : c≤1)
    (hone : (i+c)/10=1) : 9≤i := by omega

private theorem middle_select (g c d : Nat) (hg : g≤10) (hc : c≤1) (hd : d≤1)
    (hone : (g+c)/10=1)
    (hlarge : 9≤1+((g+c)%10+g%10+d)/10+((g+c)%10+g%10)%10) :
    g=9 ∧ c=1 := by
  have hopts : g=9 ∨ g=10 := by omega
  rcases hopts with hnine|hten
  · exact ⟨hnine,by omega⟩
  · have hm : (10+c)%10=c := by omega
    have hsmall : (c+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hcm : c%10=c := Nat.mod_eq_of_lt (by omega)
    rw [hten,hm] at hlarge
    simp only [Nat.reduceMod,Nat.add_zero,hsmall,hcm] at hlarge
    omega

private theorem second_inverse (f c : Nat) (hf : f≤18) (hc : c≤1)
    (he : (f+c)/10+f%10=9) : f=9 ∨ f=18 := by
  by_cases hs : f<10
  · have hm : f%10=f := Nat.mod_eq_of_lt hs
    rw [hm] at he
    by_cases hnine : f=9
    · exact Or.inl hnine
    · have hb : f≤8 := by omega
      have hd : (f+c)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hd] at he
      omega
  · have hd : (f+c)/10=1 := by omega
    have hm : f%10=f-10 := by omega
    rw [hd,hm] at he
    exact Or.inr (by omega)

private theorem predecessor_select (d c : Nat) (hd : d≤18) (hc : c≤1)
    (hone : (d+c)/10=1)
    (h : (d+c)%10+(d+1)%10=9 ∨ (d+c)%10+(d+1)%10=18) :
    (d=14 ∧ c=0) ∨ (d=18 ∧ c=1) := by
  have hd9 : 9≤d := by omega
  by_cases hnine : d=9
  · have hc1 : c=1 := by omega
    rw [hnine,hc1] at h
    omega
  · have hlo : 10≤d := by omega
    have hm : (d+c)%10=d+c-10 := by omega
    have hr : (d+1)%10=d-9 := by omega
    rw [hm,hr] at h
    omega


/-- The actual phase9 coefficient9 branch with its two later carry1
prefixes has only the genuine preceding values14/carry0 or18/carry1. -/
theorem phase9_nine_two_ones_predecessors
    (r : Nat) (R : Nat → List Nat) (P9 P11 P13 : List Nat)
    (hroot : wordAt r 9++R 9=P9++[9,9,10,0,2])
    (hone9 : exitCarry P9 (lowInAt r 9)=1)
    (hrow11 : wordAt r 11++R 11=P11++[0,1,2,5])
    (hone11 : exitCarry P11 (lowInAt r 11)=1)
    (hrow13 : wordAt r 13++R 13=P13++[3,6,5])
    (hone13 : exitCarry P13 (lowInAt r 13)=1)
    (hsteps : ∀ t, 9≤t → t<14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ Q : List Nat, ∃ d : Nat, P9=Q++[d] ∧
      ((d=14 ∧ exitCarry Q (lowInAt r 9)=0) ∨
       (d=18 ∧ exitCarry Q (lowInAt r 9)=1)) := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have hPne : P9≠[] := prefix_nonempty r (R 9) P9 hroot
  rcases List.eq_nil_or_concat P9 with hp0|⟨Q9,d,hP⟩
  · exact False.elim (hPne hp0)
  · rw [List.concat_eq_append] at hP
    have hX9 : wordAt r 9++R 9=Q9++[d,9,9,10,0,2] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have h9' : Accept (rightFrameAtCut r 9) (Q9++[d,9,9,10,0,2])
        (wordAt r 10++R 10) := by
      rw [←hX9]
      exact h9
    have hd : d≤18 := h9'.1 d (by simp)
    let c9 := exitCarry Q9 (lowInAt r 9)
    have hc9 : c9≤1 := prefix_bound r 9 Q9 [d,9,9,10,0,2]
      (wordAt r 10++R 10) h9'
    have hq9 : (d+c9)/10=1 := by
      have hh := hone9
      rw [hP] at hh
      simpa only [exit_append,exitCarry,c9] using hh
    let F := (d+c9)%10+(d+1)%10
    have hw9 := existingCorridorAdvanceWindow9 r (Q9++[d,9,9,10,0,2])
      (wordAt r 10++R 10) h9'
    obtain ⟨Q10,hQ10⟩ := odd_window_split Q9 [d,9,9,10,0,2] (lowInAt r 9) 5
    have hX10 : wordAt r 10++R 10=Q10++[F,0,0,1,1,4] := by
      have hh := hQ10.symm.trans hw9
      change Q10++oddTail [d,9,9,10,0,2] c9 5=(wordAt r 10++R 10)++[10] at hh
      rw [image9 d c9 hq9] at hh
      have he : (Q10++[F,0,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
        simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h10' : Accept (rightFrameAtCut r 10) (Q10++[F,0,0,1,1,4])
        (wordAt r 11++R 11) := by
      rw [←hX10]
      exact h10
    have hF : F≤18 := h10'.1 F (by simp)
    let c10 := exitCarry Q10 (lowInAt r 10)
    have hc10 : c10≤1 := prefix_bound r 10 Q10 [F,0,0,1,1,4]
      (wordAt r 11++R 11) h10'
    let G := (F+c10)/10+F%10
    have hG : G≤10 := second_upper F c10 hF hc10
    have hw10 := existingCorridorMiddleWindow10 r (Q10++[F,0,0,1,1,4])
      (wordAt r 11++R 11) h10'
    obtain ⟨Q11,hQ11⟩ := even_window_split Q10 [0,0,1,1,4] F
      (lowInAt r 10) 1 0 (highAAt r 10)
    have hX11 : wordAt r 11++R 11=Q11++[G,0,1,2,5] := by
      have hh := hQ11.symm.trans (by simpa only [Nat.zero_add] using hw10)
      change Q11++evenTail [F,0,0,1,1,4] c10 1 0=(wordAt r 11++R 11)++[5] at hh
      rw [image10 F c10 hF hc10] at hh
      have he : (Q11++[G,0,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
        simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame11 : (Q11++[G])++[0,1,2,5]=P11++[0,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX11.symm.trans hrow11
    have hprefix11 : Q11++[G]=P11 := List.append_cancel_right hsame11
    have h11' : Accept (rightFrameAtCut r 11) (Q11++[G,0,1,2,5])
        (wordAt r 12++R 12) := by
      rw [←hX11]
      exact h11
    let c11 := exitCarry Q11 (lowInAt r 11)
    have hc11 : c11≤1 := prefix_bound r 11 Q11 [G,0,1,2,5]
      (wordAt r 12++R 12) h11'
    have hq11 : (G+c11)/10=1 := by
      have hh := hone11
      rw [←hprefix11] at hh
      simpa only [exit_append,exitCarry,c11] using hh
    let H := (G+c11)%10+G%10
    have hw11 := existingCorridorMiddleWindow11 r (Q11++[G,0,1,2,5])
      (wordAt r 12++R 12) h11'
    obtain ⟨Q12,hQ12⟩ := odd_window_split Q11 [G,0,1,2,5] (lowInAt r 11) 5
    have hX12 : wordAt r 12++R 12=Q12++[H,1,2,4,10] := by
      have hh := hQ12.symm.trans hw11
      change Q12++oddTail [G,0,1,2,5] c11 5=(wordAt r 12++R 12)++[10] at hh
      rw [image11 G c11 hq11] at hh
      have he : (Q12++[H,1,2,4,10])++[10]=(wordAt r 12++R 12)++[10] := by
        simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h12' : Accept (rightFrameAtCut r 12) (Q12++[H,1,2,4,10])
        (wordAt r 13++R 13) := by
      rw [←hX12]
      exact h12
    have hH : H≤18 := h12'.1 H (by simp)
    let c12 := exitCarry Q12 (lowInAt r 12)
    have hc12 : c12≤1 := prefix_bound r 12 Q12 [H,1,2,4,10]
      (wordAt r 13++R 13) h12'
    let I := 1+(H+c12)/10+H%10
    have hw12 := existingCorridorMiddleWindow12 r (Q12++[H,1,2,4,10])
      (wordAt r 13++R 13) h12'
    obtain ⟨Q13,hQ13⟩ := even_window_split Q12 [1,2,4,10] H
      (lowInAt r 12) 1 0 (highAAt r 12)
    have hX13 : wordAt r 13++R 13=Q13++[I,3,6,5] := by
      have hh := hQ13.symm.trans (by simpa only [Nat.zero_add] using hw12)
      change Q13++evenTail [H,1,2,4,10] c12 1 0=(wordAt r 13++R 13)++[2] at hh
      rw [image12 H c12 hH hc12] at hh
      have he : (Q13++[I,3,6,5])++[2]=(wordAt r 13++R 13)++[2] := by
        simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame13 : (Q13++[I])++[3,6,5]=P13++[3,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX13.symm.trans hrow13
    have hprefix13 : Q13++[I]=P13 := List.append_cancel_right hsame13
    have h13' : Accept (rightFrameAtCut r 13) (Q13++[I,3,6,5])
        (wordAt r 14++R 14) := by
      rw [←hX13]
      exact h13
    let c13 := exitCarry Q13 (lowInAt r 13)
    have hc13 : c13≤1 := prefix_bound r 13 Q13 [I,3,6,5]
      (wordAt r 14++R 14) h13'
    have hq13 : (I+c13)/10=1 := by
      have hh := hone13
      rw [←hprefix13] at hh
      simpa only [exit_append,exitCarry,c13] using hh
    have hI9 : 9≤I := carry_one_lower I c13 hc13 hq13
    have hGc := middle_select G c11 c12 hG hc11 hc12 hq11 hI9
    have hFchoices := second_inverse F c10 hF hc10 hGc.1
    have hchoices := predecessor_select d c9 hd hc9 hq9 hFchoices
    exact ⟨Q9,d,hP,hchoices⟩

#print axioms phase9_nine_two_ones_predecessors
end NeutralNineCap.EightBulkPhaseNineNinePredecessors
