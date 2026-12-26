import P196.NeutralNineCap.EightBulkPhaseNineSmallNineProfile
import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! A genuine predecessor restriction for the surviving small phase9
coefficient10 branch. Three later zero-prefix resets retain the same
actual prefixes and force the preceding coefficient2/carry0 or6/carry1. -/
namespace NeutralNineCap.EightBulkPhaseNineSmallTenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PredecessorProfile (r : Nat) (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ Q : List Nat, ∃ d : Nat, ∃ P11 P13 P15 : List Nat,
    P=Q++[d] ∧
    ((d=2 ∧ exitCarry Q (lowInAt r 9)=0) ∨
     (d=6 ∧ exitCarry Q (lowInAt r 9)=1)) ∧
    wordAt r 11++R 11=P11++[6,1,1,2,5] ∧
    exitCarry P11 (lowInAt r 11)=0 ∧
    wordAt r 13++R 13=P13++[5,4,6,5] ∧
    exitCarry P13 (lowInAt r 13)=0 ∧
    wordAt r 15++R 15=P15++[9,11,4] ∧
    exitCarry P15 (lowInAt r 15)=0

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private def frame13 (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[2],[],[2],true,true,[3],[],[2],true,true,[],[4]⟩

private def frame14 (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[4],[j],[],true,true,[5],[j],[],true,true,[],[5]⟩

private theorem window13 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 13) X Z) :
    window X (lowInAt r 13) 0 [2+exitCarry X (lowInAt r 13)] [] [2]=Z++[4] := by
  change Accept (frame13 (lowInAt r 13)) X Z at h
  have hb := exit_bound X (lowInAt r 13) (lowInAt_le r 13) h.1
  rcases bit_options (exitCarry X (lowInAt r 13)) hb with he|he
  all_goals simpa [frameWindow,frame13,he] using h.2.2.1

private theorem window14 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 14) X Z) :
    window X (lowInAt r 14) 0 [4+exitCarry X (lowInAt r 14)]
      [highAAt r 14] []=Z++[5] := by
  change Accept (frame14 (lowInAt r 14) (highAAt r 14)) X Z at h
  have hb := exit_bound X (lowInAt r 14) (lowInAt_le r 14) h.1
  rcases bit_options (exitCarry X (lowInAt r 14)) hb with he|he
  all_goals simpa [frameWindow,frame14,he] using h.2.2.1

private theorem short_length_impossible (n : Nat) (h : 8+n=5) : False := by omega

private theorem prefix_nonempty (r : Nat) (R P : List Nat)
    (h : wordAt r 9++R=P++[10,9,10,0,2]) : P≠[] := by
  intro hp
  have he : wordAt r 9++R=[10,9,10,0,2] := by
    simpa only [hp,List.nil_append] using h
  have hl := congrArg List.length he
  have hh : 8+R.length=5 := by
    simpa only [List.length_append,wordAt_length,List.length_cons,
      List.length_nil,Nat.reduceAdd] using hl
  exact short_length_impossible R.length hh

private theorem image9 (d c : Nat) (hzero : (d+c)/10=0) :
    oddTail [d,10,9,10,0,2] c 5=
      [(d+c)%10+(d+1)%10,1,0,1,1,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero]

private theorem first_positive (d c : Nat) (hzero : (d+c)/10=0) :
    0<(d+c)%10+(d+1)%10 := by
  have hlt : d+c<10 := by omega
  have hm : (d+c)%10=d+c := Nat.mod_eq_of_lt hlt
  by_cases hn : d=9
  · have hc : c=0 := by omega
    rw [hn,hc]
    decide
  · have hd : d≤8 := by omega
    have hr : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hr]
    omega

private theorem image10 (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,1,0,1,1,4] c 1 0=
      [1+(f+c)/10+f%10,1,1,2,5,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : (1+(f+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(f+c)/10)%10=1+(f+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_lower (f c : Nat) (hf0 : 0<f) (hf : f≤18) (hc : c≤1) :
    2≤1+(f+c)/10+f%10 := by
  by_cases hs : f<10
  · have hm : f%10=f := Nat.mod_eq_of_lt hs
    rw [hm]
    omega
  · have hd : (f+c)/10=1 := by omega
    rw [hd]
    omega

private theorem image11 (g c : Nat) (hzero : (g+c)/10=0) :
    oddTail [g,1,1,2,5] c 5=[2*g+c,2,2,4,10,10] := by
  have hlt : g+c<10 := by omega
  have hg : g<10 := by omega
  have hm : (g+c)%10=g+c := Nat.mod_eq_of_lt hlt
  have hgm : g%10=g := Nat.mod_eq_of_lt hg
  have hs : g+c+g=2*g+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm,hgm,hs]

private theorem image12 (h c : Nat) (hh : h≤18) (hc : c≤1) :
    evenTail [h,2,2,4,10] c 1 0=
      [2+(h+c)/10+h%10,4,6,5,2] := by
  have hq : (h+c)/10≤1 := by omega
  have hd : (2+(h+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(h+c)/10)%10=2+(h+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_lower (q s : Nat) : 2≤2+q+s := by omega

private theorem image13 (i c : Nat) (hzero : (i+c)/10=0) :
    oddTail [i,4,6,5] c 2=[2*i+c,8,12,10,4] := by
  have hlt : i+c<10 := by omega
  have hi : i<10 := by omega
  have hm : (i+c)%10=i+c := Nat.mod_eq_of_lt hlt
  have him : i%10=i := Nat.mod_eq_of_lt hi
  have hs : i+c+i=2*i+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm,him,hs]

private theorem fourth_lower (i c : Nat) (hi : 2≤i) : 4≤2*i+c := by omega

private theorem image14 (j c : Nat) (hj : j≤18) (hc : c≤1) :
    evenTail [j,8,12,10] c 0 4=
      [8+(j+c)/10+j%10,11,4,5] := by
  have hq : (j+c)/10≤1 := by omega
  have hd : (8+(j+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+(j+c)/10)%10=8+(j+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem last_reset_select (j c d : Nat) (hj4 : 4≤j) (hj : j≤18)
    (hc : c≤1) (h : (8+(j+c)/10+j%10+d)/10=0) : j=10 ∧ d=0 := by
  have hlt : 8+(j+c)/10+j%10+d<10 := by omega
  by_cases hs : j<10
  · have hm : j%10=j := Nat.mod_eq_of_lt hs
    rw [hm] at hlt
    omega
  · have hd : (j+c)/10=1 := by omega
    have hm : j%10=j-10 := by omega
    rw [hd,hm] at hlt
    omega

private theorem ninth_value (c : Nat) (hc : c≤1) :
    8+(10+c)/10+10%10=9 := by omega

private theorem even_ten_select (i c : Nat) (hc : c≤1) (h : 2*i+c=10) :
    i=5 ∧ c=0 := by omega

private theorem third_inverse (h c : Nat) (hh : h≤18) (hc : c≤1)
    (he : 2+(h+c)/10+h%10=5) : h=3 ∨ h=12 := by
  by_cases hs : h<10
  · have hm : h%10=h := Nat.mod_eq_of_lt hs
    rw [hm] at he
    have hb : h≤3 := by omega
    have hd : (h+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at he
    exact Or.inl (by omega)
  · have hd : (h+c)/10=1 := by omega
    have hm : h%10=h-10 := by omega
    rw [hd,hm] at he
    exact Or.inr (by omega)

private theorem doubled_select (g c : Nat) (hg : 2≤g) (hc : c≤1)
    (h : 2*g+c=3 ∨ 2*g+c=12) : g=6 ∧ c=0 := by omega

private theorem second_inverse (f c : Nat) (hf : f≤18) (hc : c≤1)
    (he : 1+(f+c)/10+f%10=6) : f=5 ∨ f=14 := by
  by_cases hs : f<10
  · have hm : f%10=f := Nat.mod_eq_of_lt hs
    rw [hm] at he
    have hb : f≤5 := by omega
    have hd : (f+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at he
    exact Or.inl (by omega)
  · have hd : (f+c)/10=1 := by omega
    have hm : f%10=f-10 := by omega
    rw [hd,hm] at he
    exact Or.inr (by omega)

private theorem predecessor_select (d c : Nat) (hc : c≤1)
    (hzero : (d+c)/10=0)
    (h : (d+c)%10+(d+1)%10=5 ∨ (d+c)%10+(d+1)%10=14) :
    (d=2 ∧ c=0) ∨ (d=6 ∧ c=1) := by
  have hlt : d+c<10 := by omega
  by_cases hn : d=9
  · have hz : c=0 := by omega
    rw [hn,hz] at h
    omega
  · have hd : d≤8 := by omega
    have hm : (d+c)%10=d+c := Nat.mod_eq_of_lt hlt
    have hr : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hr] at h
    omega

private theorem ten_index (j : Nat) (h : 10=9+j) : j=1 := by omega


private theorem three_zero_resets_predecessor
    (r : Nat) (R : Nat → List Nat) (P9 P11 P13 P15 : List Nat)
    (hroot : wordAt r 9++R 9=P9++[10,9,10,0,2])
    (hzero9 : exitCarry P9 (lowInAt r 9)=0)
    (hrow11 : wordAt r 11++R 11=P11++[1,1,2,5])
    (hzero11 : exitCarry P11 (lowInAt r 11)=0)
    (hrow13 : wordAt r 13++R 13=P13++[4,6,5])
    (hzero13 : exitCarry P13 (lowInAt r 13)=0)
    (hrow15 : wordAt r 15++R 15=P15++[11,4])
    (hzero15 : exitCarry P15 (lowInAt r 15)=0)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    PredecessorProfile r R P9 := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have hPne : P9≠[] := prefix_nonempty r (R 9) P9 hroot
  rcases List.eq_nil_or_concat P9 with hp0|⟨Q9,d,hP⟩
  · exact False.elim (hPne hp0)
  · rw [List.concat_eq_append] at hP
    have hX9 : wordAt r 9++R 9=Q9++[d,10,9,10,0,2] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have h9' : Accept (rightFrameAtCut r 9) (Q9++[d,10,9,10,0,2])
        (wordAt r 10++R 10) := by
      rw [←hX9]
      exact h9
    let c9 := exitCarry Q9 (lowInAt r 9)
    have hc9 : c9≤1 := prefix_bound r 9 Q9 [d,10,9,10,0,2]
      (wordAt r 10++R 10) h9'
    have hq9 : (d+c9)/10=0 := by
      have hh := hzero9
      rw [hP] at hh
      simpa only [exit_append,exitCarry,c9] using hh
    let F := (d+c9)%10+(d+1)%10
    have hF0 : 0<F := first_positive d c9 hq9
    have hw9 := existingCorridorAdvanceWindow9 r (Q9++[d,10,9,10,0,2])
      (wordAt r 10++R 10) h9'
    obtain ⟨Q10,hQ10⟩ := odd_window_split Q9 [d,10,9,10,0,2] (lowInAt r 9) 5
    have hX10 : wordAt r 10++R 10=Q10++[F,1,0,1,1,4] := by
      have hh := hQ10.symm.trans hw9
      change Q10++oddTail [d,10,9,10,0,2] c9 5=(wordAt r 10++R 10)++[10] at hh
      rw [image9 d c9 hq9] at hh
      have he : (Q10++[F,1,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
        simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h10' : Accept (rightFrameAtCut r 10) (Q10++[F,1,0,1,1,4])
        (wordAt r 11++R 11) := by
      rw [←hX10]
      exact h10
    have hF : F≤18 := h10'.1 F (by simp)
    let c10 := exitCarry Q10 (lowInAt r 10)
    have hc10 : c10≤1 := prefix_bound r 10 Q10 [F,1,0,1,1,4]
      (wordAt r 11++R 11) h10'
    let G := 1+(F+c10)/10+F%10
    have hG2 : 2≤G := second_lower F c10 hF0 hF hc10
    have hw10 := existingCorridorMiddleWindow10 r (Q10++[F,1,0,1,1,4])
      (wordAt r 11++R 11) h10'
    obtain ⟨Q11,hQ11⟩ := even_window_split Q10 [1,0,1,1,4] F
      (lowInAt r 10) 1 0 (highAAt r 10)
    have hX11 : wordAt r 11++R 11=Q11++[G,1,1,2,5] := by
      have hh := hQ11.symm.trans (by simpa only [Nat.zero_add] using hw10)
      change Q11++evenTail [F,1,0,1,1,4] c10 1 0=(wordAt r 11++R 11)++[5] at hh
      rw [image10 F c10 hF hc10] at hh
      have he : (Q11++[G,1,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
        simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame11 : (Q11++[G])++[1,1,2,5]=P11++[1,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX11.symm.trans hrow11
    have hprefix11 : Q11++[G]=P11 := List.append_cancel_right hsame11
    have h11' : Accept (rightFrameAtCut r 11) (Q11++[G,1,1,2,5])
        (wordAt r 12++R 12) := by
      rw [←hX11]
      exact h11
    let c11 := exitCarry Q11 (lowInAt r 11)
    have hc11 : c11≤1 := prefix_bound r 11 Q11 [G,1,1,2,5]
      (wordAt r 12++R 12) h11'
    have hq11 : (G+c11)/10=0 := by
      have hh := hzero11
      rw [←hprefix11] at hh
      simpa only [exit_append,exitCarry,c11] using hh
    let H := 2*G+c11
    have hw11 := existingCorridorMiddleWindow11 r (Q11++[G,1,1,2,5])
      (wordAt r 12++R 12) h11'
    obtain ⟨Q12,hQ12⟩ := odd_window_split Q11 [G,1,1,2,5] (lowInAt r 11) 5
    have hX12 : wordAt r 12++R 12=Q12++[H,2,2,4,10] := by
      have hh := hQ12.symm.trans hw11
      change Q12++oddTail [G,1,1,2,5] c11 5=(wordAt r 12++R 12)++[10] at hh
      rw [image11 G c11 hq11] at hh
      have he : (Q12++[H,2,2,4,10])++[10]=(wordAt r 12++R 12)++[10] := by
        simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h12' : Accept (rightFrameAtCut r 12) (Q12++[H,2,2,4,10])
        (wordAt r 13++R 13) := by
      rw [←hX12]
      exact h12
    have hH : H≤18 := h12'.1 H (by simp)
    let c12 := exitCarry Q12 (lowInAt r 12)
    have hc12 : c12≤1 := prefix_bound r 12 Q12 [H,2,2,4,10]
      (wordAt r 13++R 13) h12'
    let I := 2+(H+c12)/10+H%10
    have hI2 : 2≤I := third_lower ((H+c12)/10) (H%10)
    have hw12 := existingCorridorMiddleWindow12 r (Q12++[H,2,2,4,10])
      (wordAt r 13++R 13) h12'
    obtain ⟨Q13,hQ13⟩ := even_window_split Q12 [2,2,4,10] H
      (lowInAt r 12) 1 0 (highAAt r 12)
    have hX13 : wordAt r 13++R 13=Q13++[I,4,6,5] := by
      have hh := hQ13.symm.trans (by simpa only [Nat.zero_add] using hw12)
      change Q13++evenTail [H,2,2,4,10] c12 1 0=(wordAt r 13++R 13)++[2] at hh
      rw [image12 H c12 hH hc12] at hh
      have he : (Q13++[I,4,6,5])++[2]=(wordAt r 13++R 13)++[2] := by
        simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame13 : (Q13++[I])++[4,6,5]=P13++[4,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX13.symm.trans hrow13
    have hprefix13 : Q13++[I]=P13 := List.append_cancel_right hsame13
    have h13' : Accept (rightFrameAtCut r 13) (Q13++[I,4,6,5])
        (wordAt r 14++R 14) := by
      rw [←hX13]
      exact h13
    let c13 := exitCarry Q13 (lowInAt r 13)
    have hc13 : c13≤1 := prefix_bound r 13 Q13 [I,4,6,5]
      (wordAt r 14++R 14) h13'
    have hq13 : (I+c13)/10=0 := by
      have hh := hzero13
      rw [←hprefix13] at hh
      simpa only [exit_append,exitCarry,c13] using hh
    let J := 2*I+c13
    have hJ4 : 4≤J := fourth_lower I c13 hI2
    have hw13 := window13 r (Q13++[I,4,6,5]) (wordAt r 14++R 14) h13'
    obtain ⟨Q14,hQ14⟩ := odd_window_split Q13 [I,4,6,5] (lowInAt r 13) 2
    have hX14 : wordAt r 14++R 14=Q14++[J,8,12,10] := by
      have hh := hQ14.symm.trans hw13
      change Q14++oddTail [I,4,6,5] c13 2=(wordAt r 14++R 14)++[4] at hh
      rw [image13 I c13 hq13] at hh
      have he : (Q14++[J,8,12,10])++[4]=(wordAt r 14++R 14)++[4] := by
        simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h14' : Accept (rightFrameAtCut r 14) (Q14++[J,8,12,10])
        (wordAt r 15++R 15) := by
      rw [←hX14]
      exact h14
    have hJ : J≤18 := h14'.1 J (by simp)
    let c14 := exitCarry Q14 (lowInAt r 14)
    have hc14 : c14≤1 := prefix_bound r 14 Q14 [J,8,12,10]
      (wordAt r 15++R 15) h14'
    let K := 8+(J+c14)/10+J%10
    have hw14 := window14 r (Q14++[J,8,12,10]) (wordAt r 15++R 15) h14'
    obtain ⟨Q15,hQ15⟩ := even_window_split Q14 [8,12,10] J
      (lowInAt r 14) 0 4 (highAAt r 14)
    have hX15 : wordAt r 15++R 15=Q15++[K,11,4] := by
      have hh := hQ15.symm.trans hw14
      change Q15++evenTail [J,8,12,10] c14 0 4=(wordAt r 15++R 15)++[5] at hh
      rw [image14 J c14 hJ hc14] at hh
      have he : (Q15++[K,11,4])++[5]=(wordAt r 15++R 15)++[5] := by
        simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame15 : (Q15++[K])++[11,4]=P15++[11,4] := by
      simpa only [List.append_assoc,List.singleton_append] using hX15.symm.trans hrow15
    have hprefix15 : Q15++[K]=P15 := List.append_cancel_right hsame15
    let c15 := exitCarry Q15 (lowInAt r 15)
    have hq15 : (K+c15)/10=0 := by
      have hh := hzero15
      rw [←hprefix15] at hh
      simpa only [exit_append,exitCarry,c15] using hh
    have hlast := last_reset_select J c14 c15 hJ4 hJ hc14 hq15
    have hJ10 : J=10 := hlast.1
    have hK9 : K=9 := by
      dsimp only [K]
      rw [hJ10]
      exact ninth_value c14 hc14
    have hIc := even_ten_select I c13 hc13 hJ10
    have hHoptions := third_inverse H c12 hH hc12 hIc.1
    have hGc := doubled_select G c11 hG2 hc11 hHoptions
    have hFoptions := second_inverse F c10 hF hc10 hGc.1
    have hchoices := predecessor_select d c9 hc9 hq9 hFoptions
    have hrow11final : wordAt r 11++R 11=Q11++[6,1,1,2,5] := by
      rw [hGc.1] at hX11
      exact hX11
    have hrow13final : wordAt r 13++R 13=Q13++[5,4,6,5] := by
      rw [hIc.1] at hX13
      exact hX13
    have hrow15final : wordAt r 15++R 15=Q15++[9,11,4] := by
      rw [hK9] at hX15
      exact hX15
    exact ⟨Q9,d,Q11,Q13,Q15,hP,hchoices,hrow11final,hGc.2,
      hrow13final,hIc.2,hrow15final,hlast.2⟩

/-- The actual small phase9 coefficient10 branch retains a correlated
preceding coefficient and three longer rows with zero-prefix carries. -/
theorem phase9_ten_prefix_predecessors
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 9++R 9=P++[10,9,10,0,2])
    (hsteps : ∀ t, 9≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    PredecessorProfile r R P := by
  obtain ⟨j,P11,P13,P15,_hj,ha,hc9,hrow11,hc11,hrow13,hc13,hrow15,hc15⟩ :=
    EightBulkPhaseNineSmallNineProfile.phase9_small_nine_profile
      r R P 10 (by decide) hroot hsteps
  have hj1 : j=1 := ten_index j ha
  have hzero9 : exitCarry P (lowInAt r 9)=0 := by
    simpa only [hj1,Nat.reduceSub] using hc9
  have h11 : wordAt r 11++R 11=P11++[1,1,2,5] := by
    simpa only [hj1] using hrow11
  have hzero11 : exitCarry P11 (lowInAt r 11)=0 := by
    simpa only [hj1,Nat.reduceSub] using hc11
  have h13 : wordAt r 13++R 13=P13++[4,6,5] := by
    simpa only [hj1,Nat.reduceAdd] using hrow13
  have hzero13 : exitCarry P13 (lowInAt r 13)=0 := by
    simpa only [hj1,Nat.reduceSub] using hc13
  have h15 : wordAt r 15++R 15=P15++[11,4] := by
    simpa only [hj1,Nat.reduceAdd] using hrow15
  exact three_zero_resets_predecessor r R P P11 P13 P15
    hroot hzero9 h11 hzero11 h13 hzero13 h15 hc15
    (fun t htlo hthi => hsteps t htlo (Nat.lt_trans hthi (by decide : 15<21)))

#print axioms phase9_ten_prefix_predecessors
end NeutralNineCap.EightBulkPhaseNineSmallTenPredecessors
