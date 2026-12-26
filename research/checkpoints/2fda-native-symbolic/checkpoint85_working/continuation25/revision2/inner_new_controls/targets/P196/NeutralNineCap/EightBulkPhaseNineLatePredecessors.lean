import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! A genuine predecessor comparison from actual9 to actual15.
The two phase9 branches keep their distinct prefix carries. The later
actual phase15 predecessor is assumed at least4, not chosen independently. -/
namespace NeutralNineCap.EightBulkPhaseNineLatePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PredecessorOptions (j x c : Nat) : Prop :=
  (j=0 ∧ (x=0 ∨ (x=1 ∧ c=0) ∨ x=5)) ∨
  (j=1 ∧ ((x=9 ∧ c=1) ∨ x=10 ∨ (x=11 ∧ c=0) ∨ (x=14 ∧ c=1) ∨ x=15))

def PredecessorProfile (r : Nat) (R : Nat → List Nat) (P9 P15 : List Nat) (j : Nat) : Prop :=
  ∃ Q9 Q10 Q11 Q12 Q13 Q14 Q15 : List Nat, ∃ x f g h i z s : Nat,
    P9=Q9++[x] ∧ exitCarry Q9 (lowInAt r 9)≤1 ∧
    PredecessorOptions j x (exitCarry Q9 (lowInAt r 9)) ∧
    wordAt r 10++R 10=Q10++[f,5+9*j,1,0,1,1,4] ∧
    wordAt r 11++R 11=Q11++[g,6,1,1,2,5] ∧
    (g+exitCarry Q11 (lowInAt r 11))/10=0 ∧ 4≤g ∧ g≤7 ∧
    wordAt r 12++R 12=Q12++[h,12,2,2,4,10] ∧
    wordAt r 13++R 13=Q13++[i,5,4,6,5] ∧
    (i+exitCarry Q13 (lowInAt r 13))/10=0 ∧
    wordAt r 14++R 14=Q14++[z,10,8,12,10] ∧
    wordAt r 15++R 15=Q15++[s,9,11,4] ∧
    (s+exitCarry Q15 (lowInAt r 15))/10=0 ∧ 4≤s ∧ P15=Q15++[s] ∧
    f=(x+exitCarry Q9 (lowInAt r 9))%10+x%10 ∧
    g=5-j+(f+exitCarry Q10 (lowInAt r 10))/10+(f+j)%10 ∧
    h=2*g+exitCarry Q11 (lowInAt r 11) ∧
    i=2+(h+exitCarry Q12 (lowInAt r 12))/10+(h+1)%10 ∧
    z=2*i+exitCarry Q13 (lowInAt r 13) ∧
    s=(z+exitCarry Q14 (lowInAt r 14))/10+(z+1)%10 ∧
    ((g=4 ∧ exitCarry Q11 (lowInAt r 11)=1) ∨
      (g=5 ∧ exitCarry Q11 (lowInAt r 11)=0) ∨
      g=6 ∨ (g=7 ∧ exitCarry Q11 (lowInAt r 11)=0))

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

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem prefix_nonempty (r : Nat) (Rs P : List Nat) (j : Nat)
    (h : wordAt r 9++Rs=P++[2+4*j,10,9,10,0,2]) : P≠[] := by
  intro hp
  have hl := congrArg List.length h
  simp only [hp,List.length_append,List.length_cons,List.length_nil,
    wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at hl
  omega

private theorem image9_extended (j x c : Nat) (hj : j≤1) (hq : (x+c)/10=j) :
    oddTail [x,2+4*j,10,9,10,0,2] c 5=
      [(x+c)%10+x%10,5+9*j,1,0,1,1,4,10] := by
  rcases bit_options j hj with rfl|rfl <;>
    simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image10_zero (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,5,1,0,1,1,4] c 1 0=
      [5+(f+c)/10+f%10,6,1,1,2,5,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : (5+(f+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(f+c)/10)%10=5+(f+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image10_one (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,14,1,0,1,1,4] c 1 0=
      [4+(f+c)/10+(f+1)%10,6,1,1,2,5,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : (14+(f+c)/10)/10=1 := by omega
  have hm : (14+(f+c)/10)%10=4+(f+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image10_extended (j f c : Nat) (hj : j≤1) (hf : f≤18) (hc : c≤1) :
    evenTail [f,5+9*j,1,0,1,1,4] c 1 0=
      [5-j+(f+c)/10+(f+j)%10,6,1,1,2,5,5] := by
  rcases bit_options j hj with rfl|rfl
  · simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using image10_zero f c hf hc
  · exact image10_one f c hf hc

private theorem second_lower (j f c : Nat) (hj : j≤1) :
    4≤5-j+(f+c)/10+(f+j)%10 := by omega


private theorem image11_extended (g c : Nat) (hzero : (g+c)/10=0) :
    oddTail [g,6,1,1,2,5] c 5=[2*g+c,12,2,2,4,10,10] := by
  have hlt : g+c<10 := by omega
  have hg : g<10 := by omega
  have hm : (g+c)%10=g+c := Nat.mod_eq_of_lt hlt
  have hgm : g%10=g := Nat.mod_eq_of_lt hg
  have hs : g+c+g=2*g+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm,hgm,hs]

private theorem image12_extended (h c : Nat) (hh : h≤18) (hc : c≤1) :
    evenTail [h,12,2,2,4,10] c 1 0=
      [2+(h+c)/10+(h+1)%10,5,4,6,5,2] := by
  have hq : (h+c)/10≤1 := by omega
  have hd : (12+(h+c)/10)/10=1 := by omega
  have hm : (12+(h+c)/10)%10=2+(h+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_lower (q s : Nat) : 2≤2+q+s := by omega

private theorem image13_extended (i c : Nat) (hzero : (i+c)/10=0) :
    oddTail [i,5,4,6,5] c 2=[2*i+c,10,8,12,10,4] := by
  have hlt : i+c<10 := by omega
  have hi : i<10 := by omega
  have hm : (i+c)%10=i+c := Nat.mod_eq_of_lt hlt
  have him : i%10=i := Nat.mod_eq_of_lt hi
  have hs : i+c+i=2*i+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm,him,hs]

private theorem image14_extended (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,10,8,12,10] c 0 4=
      [(z+c)/10+(z+1)%10,9,11,4,5] := by
  have hq : (z+c)/10≤1 := by omega
  have hd : (10+(z+c)/10)/10=1 := by omega
  have hm : (10+(z+c)/10)%10=(z+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem zero_quotient_bound (s c : Nat) (h : (s+c)/10=0) : s≤9 := by
  omega

private theorem late_inverse (z c : Nat) (hz : z≤18) (hc : c≤1)
    (hlo : 4≤(z+c)/10+(z+1)%10) (hhi : (z+c)/10+(z+1)%10≤9) :
    (3≤z ∧ z≤8) ∨ (12≤z ∧ z≤17) := by
  by_cases hs : z<9
  · have hd : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at hlo hhi
    exact Or.inl ⟨by omega,by omega⟩
  · by_cases hn : z=9
    · subst z
      have hd : (9+c)/10≤1 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hlo
      omega
    · have hd : (z+c)/10=1 := by omega
      have hm : (z+1)%10=z-9 := by omega
      rw [hd,hm] at hlo hhi
      exact Or.inr ⟨by omega,by omega⟩

private theorem doubled_inverse (i c : Nat) (hi : 2≤i) (hc : c≤1)
    (h : (3≤2*i+c ∧ 2*i+c≤8) ∨ (12≤2*i+c ∧ 2*i+c≤17)) :
    i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 ∨ i=8 := by omega

private theorem third_inverse (h c : Nat) (hlo : 8≤h) (hh : h≤18) (hc : c≤1)
    (he : 2+(h+c)/10+(h+1)%10=2 ∨ 2+(h+c)/10+(h+1)%10=3 ∨
      2+(h+c)/10+(h+1)%10=4 ∨ 2+(h+c)/10+(h+1)%10=6 ∨
      2+(h+c)/10+(h+1)%10=7 ∨ 2+(h+c)/10+(h+1)%10=8) :
    h=9 ∨ h=10 ∨ h=12 ∨ h=13 ∨ h=14 := by
  by_cases hs : h<10
  · have hh8 : h=8 ∨ h=9 := by omega
    rcases hh8 with rfl|hh9
    · have hd : (8+c)/10=0 := Nat.div_eq_of_lt (by omega)
      simp only [hd,Nat.reduceAdd,Nat.reduceMod] at he
      omega
    · exact Or.inl hh9
  · have hd : (h+c)/10=1 := by omega
    have hm : (h+1)%10=h-9 := by omega
    rw [hd,hm] at he
    omega

private theorem fourth_lower (g c : Nat) (hg : 4≤g) : 8≤2*g+c := by omega

private theorem second_refined (g c : Nat) (hc : c≤1)
    (h : 2*g+c=9 ∨ 2*g+c=10 ∨ 2*g+c=12 ∨ 2*g+c=13 ∨ 2*g+c=14) :
    (g=4 ∧ c=1) ∨ (g=5 ∧ c=0) ∨ g=6 ∨ (g=7 ∧ c=0) := by omega

private theorem second_upper (g c : Nat)
    (h : (g=4 ∧ c=1) ∨ (g=5 ∧ c=0) ∨ g=6 ∨ (g=7 ∧ c=0)) : g≤7 := by
  omega

private theorem zero_second_inverse (f c : Nat) (hf : f≤18) (hc : c≤1)
    (h : 5+(f+c)/10+f%10≤7) : f≤2 ∨ f=10 ∨ f=11 := by
  by_cases hs : f<10
  · have hm : f%10=f := Nat.mod_eq_of_lt hs
    rw [hm] at h
    exact Or.inl (by omega)
  · have hd : (f+c)/10=1 := by omega
    have hm : f%10=f-10 := by omega
    rw [hd,hm] at h
    omega

private theorem one_second_inverse (f c : Nat) (hf : f≤18) (hc : c≤1)
    (h : 4+(f+c)/10+(f+1)%10≤7) : f≤2 ∨ f=9 ∨ f=10 ∨ f=11 := by
  by_cases hs : f<9
  · have hm : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at h
    exact Or.inl (by omega)
  · by_cases hn : f=9
    · exact Or.inr (Or.inl hn)
    · have hd : (f+c)/10=1 := by omega
      have hm : (f+1)%10=f-9 := by omega
      rw [hd,hm] at h
      omega

private theorem zero_predecessor (x c : Nat) (hc : c≤1) (hq : (x+c)/10=0)
    (h : (x+c)%10+x%10≤2 ∨ (x+c)%10+x%10=10 ∨ (x+c)%10+x%10=11) :
    x=0 ∨ (x=1 ∧ c=0) ∨ x=5 := by
  have hlt : x+c<10 := by omega
  have hx : x<10 := by omega
  have hm : (x+c)%10=x+c := Nat.mod_eq_of_lt hlt
  have hxm : x%10=x := Nat.mod_eq_of_lt hx
  rw [hm,hxm] at h
  omega

private theorem one_predecessor (x c : Nat) (hc : c≤1) (hq : (x+c)/10=1)
    (h : (x+c)%10+x%10≤2 ∨ (x+c)%10+x%10=9 ∨
      (x+c)%10+x%10=10 ∨ (x+c)%10+x%10=11) :
    (x=9 ∧ c=1) ∨ x=10 ∨ (x=11 ∧ c=0) ∨ (x=14 ∧ c=1) ∨ x=15 := by
  by_cases hs : x<10
  · exact Or.inl ⟨by omega,by omega⟩
  · have hm : (x+c)%10=x+c-10 := by omega
    have hxm : x%10=x-10 := by omega
    rw [hm,hxm] at h
    omega

private theorem predecessor_select (j x c f q : Nat) (hj : j≤1) (hc : c≤1)
    (hq : (x+c)/10=j) (hf : f=(x+c)%10+x%10) (hfb : f≤18) (hqb : q≤1)
    (hg : 5-j+(f+q)/10+(f+j)%10≤7) : PredecessorOptions j x c := by
  rcases bit_options j hj with rfl|rfl
  · have hh : 5+(f+q)/10+f%10≤7 := by
      simpa only [Nat.sub_zero,Nat.add_zero] using hg
    have ho := zero_second_inverse f q hfb hqb hh
    rw [hf] at ho
    exact Or.inl ⟨rfl,zero_predecessor x c hc hq ho⟩
  · have hh : 4+(f+q)/10+(f+1)%10≤7 := hg
    have ho := one_second_inverse f q hfb hqb hh
    rw [hf] at ho
    exact Or.inr ⟨rfl,one_predecessor x c hc hq ho⟩

/-- The actual phase9 predecessor and the actual phase15 predecessor are
compared through all six intervening edges. -/
theorem phase9_late_predecessors
    (r : Nat) (R : Nat → List Nat) (P9 P11 P13 P15 : List Nat) (j : Nat)
    (hj : j≤1)
    (hroot : wordAt r 9++R 9=P9++[2+4*j,10,9,10,0,2])
    (hcarry9 : exitCarry P9 (lowInAt r 9)=j)
    (hrow11 : wordAt r 11++R 11=P11++[6,1,1,2,5])
    (hzero11 : exitCarry P11 (lowInAt r 11)=0)
    (hrow13 : wordAt r 13++R 13=P13++[5,4,6,5])
    (hzero13 : exitCarry P13 (lowInAt r 13)=0)
    (hrow15 : wordAt r 15++R 15=P15++[9,11,4])
    (hzero15 : exitCarry P15 (lowInAt r 15)=0)
    (hlate : ∃ Q : List Nat, ∃ s : Nat, P15=Q++[s] ∧ 4≤s)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    PredecessorProfile r R P9 P15 j := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have hPne : P9≠[] := prefix_nonempty r (R 9) P9 j hroot
  rcases List.eq_nil_or_concat P9 with hp0|⟨Q9,x,hP⟩
  · exact False.elim (hPne hp0)
  · rw [List.concat_eq_append] at hP
    have hX9 : wordAt r 9++R 9=Q9++[x,2+4*j,10,9,10,0,2] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have h9' : Accept (rightFrameAtCut r 9) (Q9++[x,2+4*j,10,9,10,0,2])
        (wordAt r 10++R 10) := by
      rw [←hX9]
      exact h9
    let c9 := exitCarry Q9 (lowInAt r 9)
    have hc9 : c9≤1 := prefix_bound r 9 Q9 [x,2+4*j,10,9,10,0,2]
      (wordAt r 10++R 10) h9'
    have hq9 : (x+c9)/10=j := by
      have hh := hcarry9
      rw [hP] at hh
      simpa only [exit_append,exitCarry,c9] using hh
    let F := (x+c9)%10+x%10
    have hw9 := existingCorridorAdvanceWindow9 r (Q9++[x,2+4*j,10,9,10,0,2])
      (wordAt r 10++R 10) h9'
    obtain ⟨Q10,hQ10⟩ := odd_window_split Q9 [x,2+4*j,10,9,10,0,2] (lowInAt r 9) 5
    have hX10 : wordAt r 10++R 10=Q10++[F,5+9*j,1,0,1,1,4] := by
      have hh := hQ10.symm.trans hw9
      change Q10++oddTail [x,2+4*j,10,9,10,0,2] c9 5=
        (wordAt r 10++R 10)++[10] at hh
      rw [image9_extended j x c9 hj hq9] at hh
      have he : (Q10++[F,5+9*j,1,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
        simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h10' : Accept (rightFrameAtCut r 10) (Q10++[F,5+9*j,1,0,1,1,4])
        (wordAt r 11++R 11) := by
      rw [←hX10]
      exact h10
    have hF : F≤18 := h10'.1 F (by simp)
    let c10 := exitCarry Q10 (lowInAt r 10)
    have hc10 : c10≤1 := prefix_bound r 10 Q10 [F,5+9*j,1,0,1,1,4]
      (wordAt r 11++R 11) h10'
    let G := 5-j+(F+c10)/10+(F+j)%10
    have hG4 : 4≤G := second_lower j F c10 hj
    have hw10 := existingCorridorMiddleWindow10 r (Q10++[F,5+9*j,1,0,1,1,4])
      (wordAt r 11++R 11) h10'
    obtain ⟨Q11,hQ11⟩ := even_window_split Q10 [5+9*j,1,0,1,1,4] F
      (lowInAt r 10) 1 0 (highAAt r 10)
    have hX11 : wordAt r 11++R 11=Q11++[G,6,1,1,2,5] := by
      have hh := hQ11.symm.trans (by simpa only [Nat.zero_add] using hw10)
      change Q11++evenTail [F,5+9*j,1,0,1,1,4] c10 1 0=
        (wordAt r 11++R 11)++[5] at hh
      rw [image10_extended j F c10 hj hF hc10] at hh
      have he : (Q11++[G,6,1,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
        simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame11 : (Q11++[G])++[6,1,1,2,5]=P11++[6,1,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX11.symm.trans hrow11
    have hprefix11 : Q11++[G]=P11 := List.append_cancel_right hsame11
    have h11' : Accept (rightFrameAtCut r 11) (Q11++[G,6,1,1,2,5])
        (wordAt r 12++R 12) := by
      rw [←hX11]
      exact h11
    let c11 := exitCarry Q11 (lowInAt r 11)
    have hc11 : c11≤1 := prefix_bound r 11 Q11 [G,6,1,1,2,5]
      (wordAt r 12++R 12) h11'
    have hq11 : (G+c11)/10=0 := by
      have hh := hzero11
      rw [←hprefix11] at hh
      simpa only [exit_append,exitCarry,c11] using hh
    let H := 2*G+c11
    have hH8 : 8≤H := fourth_lower G c11 hG4
    have hw11 := existingCorridorMiddleWindow11 r (Q11++[G,6,1,1,2,5])
      (wordAt r 12++R 12) h11'
    obtain ⟨Q12,hQ12⟩ := odd_window_split Q11 [G,6,1,1,2,5] (lowInAt r 11) 5
    have hX12 : wordAt r 12++R 12=Q12++[H,12,2,2,4,10] := by
      have hh := hQ12.symm.trans hw11
      change Q12++oddTail [G,6,1,1,2,5] c11 5=(wordAt r 12++R 12)++[10] at hh
      rw [image11_extended G c11 hq11] at hh
      have he : (Q12++[H,12,2,2,4,10])++[10]=(wordAt r 12++R 12)++[10] := by
        simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h12' : Accept (rightFrameAtCut r 12) (Q12++[H,12,2,2,4,10])
        (wordAt r 13++R 13) := by
      rw [←hX12]
      exact h12
    have hH : H≤18 := h12'.1 H (by simp)
    let c12 := exitCarry Q12 (lowInAt r 12)
    have hc12 : c12≤1 := prefix_bound r 12 Q12 [H,12,2,2,4,10]
      (wordAt r 13++R 13) h12'
    let I := 2+(H+c12)/10+(H+1)%10
    have hI2 : 2≤I := third_lower ((H+c12)/10) ((H+1)%10)
    have hw12 := existingCorridorMiddleWindow12 r (Q12++[H,12,2,2,4,10])
      (wordAt r 13++R 13) h12'
    obtain ⟨Q13,hQ13⟩ := even_window_split Q12 [12,2,2,4,10] H
      (lowInAt r 12) 1 0 (highAAt r 12)
    have hX13 : wordAt r 13++R 13=Q13++[I,5,4,6,5] := by
      have hh := hQ13.symm.trans (by simpa only [Nat.zero_add] using hw12)
      change Q13++evenTail [H,12,2,2,4,10] c12 1 0=(wordAt r 13++R 13)++[2] at hh
      rw [image12_extended H c12 hH hc12] at hh
      have he : (Q13++[I,5,4,6,5])++[2]=(wordAt r 13++R 13)++[2] := by
        simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame13 : (Q13++[I])++[5,4,6,5]=P13++[5,4,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hX13.symm.trans hrow13
    have hprefix13 : Q13++[I]=P13 := List.append_cancel_right hsame13
    have h13' : Accept (rightFrameAtCut r 13) (Q13++[I,5,4,6,5])
        (wordAt r 14++R 14) := by
      rw [←hX13]
      exact h13
    let c13 := exitCarry Q13 (lowInAt r 13)
    have hc13 : c13≤1 := prefix_bound r 13 Q13 [I,5,4,6,5]
      (wordAt r 14++R 14) h13'
    have hq13 : (I+c13)/10=0 := by
      have hh := hzero13
      rw [←hprefix13] at hh
      simpa only [exit_append,exitCarry,c13] using hh
    let J := 2*I+c13
    have hw13 := window13 r (Q13++[I,5,4,6,5]) (wordAt r 14++R 14) h13'
    obtain ⟨Q14,hQ14⟩ := odd_window_split Q13 [I,5,4,6,5] (lowInAt r 13) 2
    have hX14 : wordAt r 14++R 14=Q14++[J,10,8,12,10] := by
      have hh := hQ14.symm.trans hw13
      change Q14++oddTail [I,5,4,6,5] c13 2=(wordAt r 14++R 14)++[4] at hh
      rw [image13_extended I c13 hq13] at hh
      have he : (Q14++[J,10,8,12,10])++[4]=(wordAt r 14++R 14)++[4] := by
        simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h14' : Accept (rightFrameAtCut r 14) (Q14++[J,10,8,12,10])
        (wordAt r 15++R 15) := by
      rw [←hX14]
      exact h14
    have hJ : J≤18 := h14'.1 J (by simp)
    let c14 := exitCarry Q14 (lowInAt r 14)
    have hc14 : c14≤1 := prefix_bound r 14 Q14 [J,10,8,12,10]
      (wordAt r 15++R 15) h14'
    let K := (J+c14)/10+(J+1)%10
    have hw14 := window14 r (Q14++[J,10,8,12,10]) (wordAt r 15++R 15) h14'
    obtain ⟨Q15,hQ15⟩ := even_window_split Q14 [10,8,12,10] J
      (lowInAt r 14) 0 4 (highAAt r 14)
    have hX15 : wordAt r 15++R 15=Q15++[K,9,11,4] := by
      have hh := hQ15.symm.trans hw14
      change Q15++evenTail [J,10,8,12,10] c14 0 4=(wordAt r 15++R 15)++[5] at hh
      rw [image14_extended J c14 hJ hc14] at hh
      have he : (Q15++[K,9,11,4])++[5]=(wordAt r 15++R 15)++[5] := by
        simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame15 : (Q15++[K])++[9,11,4]=P15++[9,11,4] := by
      simpa only [List.append_assoc,List.singleton_append] using hX15.symm.trans hrow15
    have hprefix15 : Q15++[K]=P15 := List.append_cancel_right hsame15
    let c15 := exitCarry Q15 (lowInAt r 15)
    have hq15 : (K+c15)/10=0 := by
      have hh := hzero15
      rw [←hprefix15] at hh
      simpa only [exit_append,exitCarry,c15] using hh
    obtain ⟨U,s,hU,hs⟩ := hlate
    have hKs : K=s := last_cell_eq Q15 U K s (hprefix15.trans hU)
    have hK4 : 4≤K := by rw [hKs]; exact hs
    have hK9 : K≤9 := zero_quotient_bound K c15 hq15
    have hJoptions := late_inverse J c14 hJ hc14 hK4 hK9
    have hIoptions := doubled_inverse I c13 hI2 hc13 hJoptions
    have hHoptions := third_inverse H c12 hH8 hH hc12 hIoptions
    have hGoptions := second_refined G c11 hc11 hHoptions
    have hG7 : G≤7 := second_upper G c11 hGoptions
    have hchoices := predecessor_select j x c9 F c10 hj hc9 hq9 rfl hF hc10 hG7
    exact ⟨Q9,Q10,Q11,Q12,Q13,Q14,Q15,x,F,G,H,I,J,K,hP,hc9,hchoices,
      hX10,hX11,hq11,hG4,hG7,hX12,hX13,hq13,hX14,hX15,hq15,hK4,
      hprefix15.symm,rfl,rfl,rfl,rfl,rfl,rfl,hGoptions⟩

#print axioms phase9_late_predecessors
end NeutralNineCap.EightBulkPhaseNineLatePredecessors
