import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFirstCropFivePredecessors
import P196.NeutralNineCap.EightBulkSecondCropFourPrefix

/-! A correlated phase9 small-leading route. The accepted predecessor
law fixes the carry after its leading cell; the actual second crop then
retains a single bit across the phase9,11,13 and15 prefixes. -/
namespace NeutralNineCap.EightBulkPhaseNineSmallNineProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFirstCropFivePredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def SmallProfile (r : Nat) (R : Nat → List Nat) (P : List Nat) (a : Nat) : Prop :=
  ∃ j P11 P13 P15,
    j≤1 ∧ a=9+j ∧ exitCarry P (lowInAt r 9)=1-j ∧
    wordAt r 11++R 11=P11++[j,1,2,5] ∧
    exitCarry P11 (lowInAt r 11)=1-j ∧
    wordAt r 13++R 13=P13++[3+j,6,5] ∧
    exitCarry P13 (lowInAt r 13)=1-j ∧
    wordAt r 15++R 15=P15++[10+j,4] ∧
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

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh


private theorem ten_exit (c : Nat) (hc : c≤1) : (10+c)/10=1 := by omega

private theorem nine_exit (c : Nat) (hc : c≤1) (h : (9+c)/10=1) : c=1 := by omega

private theorem ten_predecessor_carry (c : Nat) (h : PrefixOptions 0 10 c) : c=1 := by
  rcases h with hone|hzero
  · exact hone.2
  · rcases hzero.1 with h15|h16|h17 <;> omega

private theorem suffix_predecessor_match (P Q : List Nat) (a x : Nat)
    (h : P++[a,9,10,0,2]=Q++[x,0,2]) :
    x=10 ∧ Q=P++[a,9] := by
  have he : ((P++[a,9])++[10])++[0,2]=(Q++[x])++[0,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  have hh : (P++[a,9])++[10]=Q++[x] := List.append_cancel_right he
  have hx : (10 : Nat)=x := last_cell_eq (P++[a,9]) Q 10 x hh
  have hh' : (P++[a,9])++[10]=Q++[10] := by
    rw [←hx] at hh
    exact hh
  exact ⟨hx.symm,(List.append_cancel_right hh').symm⟩


private theorem after_leading_carry_one
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : wordAt r 9++R 9=P++[a,9,10,0,2])
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    exitCarry (P++[a]) (lowInAt r 9)=1 := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h9' : Accept (rightFrameAtCut r 9) (P++[a,9,10,0,2])
      (wordAt r 10++R 10) := by
    rw [←hroot]
    exact h9
  have h9cat : Accept (rightFrameAtCut r 9) ((P++[a,9])++[10,0,2])
      (wordAt r 10++R 10) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h9'
  have hbefore10 : exitCarry (P++[a,9]) (lowInAt r 9)≤1 :=
    prefix_bound r 9 (P++[a,9]) [10,0,2] (wordAt r 10++R 10) h9cat
  have htotal : exitCarry (P++[a,9,10]) (lowInAt r 9)=1 := by
    have hh : exitCarry ((P++[a,9])++[10]) (lowInAt r 9)=1 := by
      rw [exit_append]
      exact ten_exit (exitCarry (P++[a,9]) (lowInAt r 9)) hbefore10
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
  have hshort : wordAt r 9++R 9=(P++[a,9,10])++[0,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q,x,_,_,hQ,hoptions,_,_⟩ :=
    phase9_zero_or_five_two_predecessor r
      (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      (P++[a,9,10]) 0 (by decide) hshort htotal h9
      (hsteps 10 (by decide) (by decide))
      (hsteps 11 (by decide) (by decide))
      (hsteps 12 (by decide) (by decide))
      (hsteps 13 (by decide) (by decide))
      (hsteps 14 (by decide) (by decide))
  change wordAt r 9++R 9=Q++[x,0,2] at hQ
  have hsame := suffix_predecessor_match P Q a x (hroot.symm.trans hQ)
  rw [hsame.1,hsame.2] at hoptions
  have hcarry9 := ten_predecessor_carry
    (exitCarry (P++[a,9]) (lowInAt r 9)) hoptions
  have h9cat' : Accept (rightFrameAtCut r 9) ((P++[a])++[9,10,0,2])
      (wordAt r 10++R 10) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h9'
  have hc := prefix_bound r 9 (P++[a]) [9,10,0,2] (wordAt r 10++R 10) h9cat'
  have hq : (9+exitCarry (P++[a]) (lowInAt r 9))/10=1 := by
    have hh : exitCarry ((P++[a])++[9]) (lowInAt r 9)=1 := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcarry9
    simpa only [exit_append,exitCarry] using hh
  exact nine_exit (exitCarry (P++[a]) (lowInAt r 9)) hc hq


private theorem small_source_options (a c : Nat)
    (ha : a≤10) (hc : c≤1) (hreset : (a+c)/10=1) :
    (a=9 ∧ c=1) ∨ a=10 := by omega

private theorem first_bound (a c : Nat)
    (ha : a≤10) (hc : c≤1) (hreset : (a+c)/10=1) :
    (a+c)%10+(a+1)%10≤2 := by
  rcases small_source_options a c ha hc hreset with ⟨rfl,rfl⟩|rfl
  · decide
  · rcases bit_options c hc with rfl|rfl <;> decide

private theorem source_selection (a c b : Nat)
    (ha : a≤10) (hc : c≤1) (hreset : (a+c)/10=1)
    (hb : b=(a+c)%10+(a+1)%10) (hsmall : b≤1) :
    a=9+b ∧ c=1-b := by
  rcases small_source_options a c ha hc hreset with ⟨rfl,rfl⟩|rfl
  · omega
  · rcases bit_options c hc with rfl|rfl <;> constructor <;> omega

private theorem image9 (a c : Nat) (hreset : (a+c)/10=1) :
    oddTail [a,9,10,0,2] c 5=
      [(a+c)%10+(a+1)%10,0,1,1,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset]

private theorem image10 (a c : Nat) (ha : a≤2) (hc : c≤1) :
    evenTail [a,0,1,1,4] c 1 0=[a,1,2,5,5] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image11 (a c : Nat) (ha : a≤2) (hc : c≤1) :
    oddTail [a,1,2,5] c 5=[2*a+c,2,4,10,10] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hr : a%10=a := Nat.mod_eq_of_lt (by omega)
  have hs : a+c+a=2*a+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hr,hs]

private theorem second_bound (a c : Nat) (ha : a≤2) (hc : c≤1) : 2*a+c≤5 := by omega

private theorem image12 (a c : Nat) (ha : a≤5) (hc : c≤1) :
    evenTail [a,2,4,10] c 1 0=[2+a,6,5,2] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_bounds (a c : Nat) (ha : a≤2) (hc : c≤1) :
    2≤2+(2*a+c) ∧ 2+(2*a+c)≤7 := by omega

private theorem image13 (a c : Nat) (ha : a≤7) (hc : c≤1) :
    oddTail [a,6,5] c 2=[2*a+c,12,10,4] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hr : a%10=a := Nat.mod_eq_of_lt (by omega)
  have hs : a+c+a=2*a+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hr,hs]

private theorem fourth_bound (a c : Nat) (hh : a≤7) (hc : c≤1) :
    2*a+c≤15 := by omega

private theorem image14 (a c : Nat) (ha : a≤15) (hc : c≤1) :
    evenTail [a,12,10] c 0 4=
      [2+(a+c)/10+(a+1)%10,4,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (12+(a+c)/10)/10=1 := by omega
  have hm : (12+(a+c)/10)%10=2+(a+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]


private theorem four_prefix_lower (a c : Nat)
    (h : EightBulkSecondCropFourPrefix.FourPrefixOptions a c) : 10≤a := by
  rcases h with h10|h11|h12|h13 <;> omega

private theorem fifteenth_inverse (a c e : Nat)
    (hh : a≤15) (hc : c≤1)
    (h : EightBulkSecondCropFourPrefix.FourPrefixOptions
      (2+(a+c)/10+(a+1)%10) e) :
    (a=7 ∨ a=8) ∧ e=0 := by
  by_cases hsmall : a≤8
  · have hdiv : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have hform : 2+(a+c)/10+(a+1)%10=a+3 := by
      rw [hdiv,hmod]
      omega
    have ho : EightBulkSecondCropFourPrefix.FourPrefixOptions (a+3) e := by
      rw [←hform]
      exact h
    rcases ho with h10|h11|h12|h13
    · exact ⟨Or.inl (by omega),h10.2⟩
    · exact ⟨Or.inr (by omega),h11.2⟩
    · exact False.elim (by omega)
    · exact False.elim (by omega)
  · have hmin := four_prefix_lower (2+(a+c)/10+(a+1)%10) e h
    by_cases hnine : a=9
    · have hq : (a+c)/10≤1 := by omega
      rw [hnine] at hmin hq
      exact False.elim (by omega)
    · have hten : 10≤a := by omega
      have hdiv : (a+c)/10=1 := by omega
      have hmod : (a+1)%10=a-9 := by omega
      rw [hdiv,hmod] at hmin
      exact False.elim (by omega)

private theorem profile_selection (a c d : Nat)
    (hc : c≤1) (hd : d≤1)
    (h : 2*(2+(2*a+c))+d=7 ∨ 2*(2+(2*a+c))+d=8) :
    a≤1 ∧ c=1-a ∧ d=1-a ∧
      2+(2*a+c)=3+a ∧ 2*(2+(2*a+c))+d=7+a := by
  rcases h with h7|h8 <;> omega

private theorem fifteenth_value (a c : Nat) (ha : a≤1) (hc : c≤1) :
    2+(7+a+c)/10+(7+a+1)%10=10+a := by
  have hd : (7+a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+a+1)%10=7+a+1 := Nat.mod_eq_of_lt (by omega)
  rw [hd,hm]
  omega


/-- A leading coefficient at most10 in this actual phase9 suffix
retains a single correlated bit through the second moving crop. -/
theorem phase9_small_nine_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (a : Nat)
    (ha : a≤10) (hroot : wordAt r 9++R 9=P++[a,9,10,0,2])
    (hsteps : ∀ t, 9≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    SmallProfile r R P a := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have hafter := after_leading_carry_one r R P a hroot
    (fun t htlo hthi => hsteps t htlo (Nat.lt_trans hthi (by decide : 15<21)))
  have h9' : Accept (rightFrameAtCut r 9) (P++[a,9,10,0,2])
      (wordAt r 10++R 10) := by
    rw [←hroot]
    exact h9
  let c9 := exitCarry P (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound r 9 P [a,9,10,0,2] (wordAt r 10++R 10) h9'
  have hq9 : (a+c9)/10=1 := by
    simpa only [exit_append,exitCarry,c9] using hafter
  let B := (a+c9)%10+(a+1)%10
  have hB : B≤2 := first_bound a c9 ha hc9 hq9
  have hw9 := existingCorridorAdvanceWindow9 r (P++[a,9,10,0,2])
    (wordAt r 10++R 10) h9'
  obtain ⟨P10,hP10⟩ := odd_window_split P [a,9,10,0,2] (lowInAt r 9) 5
  have hX10 : wordAt r 10++R 10=P10++[B,0,1,1,4] := by
    have hh := hP10.symm.trans hw9
    change P10++oddTail [a,9,10,0,2] c9 5=(wordAt r 10++R 10)++[10] at hh
    rw [image9 a c9 hq9] at hh
    have he : (P10++[B,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h10' : Accept (rightFrameAtCut r 10) (P10++[B,0,1,1,4])
      (wordAt r 11++R 11) := by
    rw [←hX10]
    exact h10
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound r 10 P10 [B,0,1,1,4]
    (wordAt r 11++R 11) h10'
  have hw10 := existingCorridorMiddleWindow10 r (P10++[B,0,1,1,4])
    (wordAt r 11++R 11) h10'
  obtain ⟨P11,hP11⟩ := even_window_split P10 [0,1,1,4] B
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : wordAt r 11++R 11=P11++[B,1,2,5] := by
    have hh := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [B,0,1,1,4] c10 1 0=(wordAt r 11++R 11)++[5] at hh
    rw [image10 B c10 hB hc10] at hh
    have he : (P11++[B,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm


  have h11' : Accept (rightFrameAtCut r 11) (P11++[B,1,2,5])
      (wordAt r 12++R 12) := by
    rw [←hX11]
    exact h11
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound r 11 P11 [B,1,2,5]
    (wordAt r 12++R 12) h11'
  let G := 2*B+c11
  have hG : G≤5 := second_bound B c11 hB hc11
  have hw11 := existingCorridorMiddleWindow11 r (P11++[B,1,2,5])
    (wordAt r 12++R 12) h11'
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [B,1,2,5] (lowInAt r 11) 5
  have hX12 : wordAt r 12++R 12=P12++[G,2,4,10] := by
    have hh := hP12.symm.trans hw11
    change P12++oddTail [B,1,2,5] c11 5=(wordAt r 12++R 12)++[10] at hh
    rw [image11 B c11 hB hc11] at hh
    have he : (P12++[G,2,4,10])++[10]=(wordAt r 12++R 12)++[10] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h12' : Accept (rightFrameAtCut r 12) (P12++[G,2,4,10])
      (wordAt r 13++R 13) := by
    rw [←hX12]
    exact h12
  let c12 := exitCarry P12 (lowInAt r 12)
  have hc12 : c12≤1 := prefix_bound r 12 P12 [G,2,4,10]
    (wordAt r 13++R 13) h12'
  let D := 2+G
  have hD : 2≤D ∧ D≤7 := third_bounds B c11 hB hc11
  have hw12 := existingCorridorMiddleWindow12 r (P12++[G,2,4,10])
    (wordAt r 13++R 13) h12'
  obtain ⟨P13,hP13⟩ := even_window_split P12 [2,4,10] G
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hX13 : wordAt r 13++R 13=P13++[D,6,5] := by
    have hh := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [G,2,4,10] c12 1 0=(wordAt r 13++R 13)++[2] at hh
    rw [image12 G c12 hG hc12] at hh
    have he : (P13++[D,6,5])++[2]=(wordAt r 13++R 13)++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h13' : Accept (rightFrameAtCut r 13) (P13++[D,6,5])
      (wordAt r 14++R 14) := by
    rw [←hX13]
    exact h13
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := prefix_bound r 13 P13 [D,6,5]
    (wordAt r 14++R 14) h13'
  let H := 2*D+c13
  have hH : H≤15 := fourth_bound D c13 hD.2 hc13
  have hw13 := window13 r (P13++[D,6,5]) (wordAt r 14++R 14) h13'
  obtain ⟨P14,hP14⟩ := odd_window_split P13 [D,6,5] (lowInAt r 13) 2
  have hX14 : wordAt r 14++R 14=P14++[H,12,10] := by
    have hh := hP14.symm.trans hw13
    change P14++oddTail [D,6,5] c13 2=(wordAt r 14++R 14)++[4] at hh
    rw [image13 D c13 hD.2 hc13] at hh
    have he : (P14++[H,12,10])++[4]=(wordAt r 14++R 14)++[4] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm


  have h14' : Accept (rightFrameAtCut r 14) (P14++[H,12,10])
      (wordAt r 15++R 15) := by
    rw [←hX14]
    exact h14
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := prefix_bound r 14 P14 [H,12,10]
    (wordAt r 15++R 15) h14'
  let T := 2+(H+c14)/10+(H+1)%10
  have hw14 := window14 r (P14++[H,12,10]) (wordAt r 15++R 15) h14'
  obtain ⟨P15,hP15⟩ := even_window_split P14 [12,10] H
    (lowInAt r 14) 0 4 (highAAt r 14)
  have hX15 : wordAt r 15++R 15=P15++[T,4] := by
    have hh := hP15.symm.trans hw14
    change P15++evenTail [H,12,10] c14 0 4=(wordAt r 15++R 15)++[5] at hh
    rw [image14 H c14 hH hc14] at hh
    have he : (P15++[T,4])++[5]=(wordAt r 15++R 15)++[5] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hoptions := EightBulkSecondCropFourPrefix.phase15_four_prefix_options
    r (R 15) (R 16) (R 17) (R 18) (R 19) (R 20) (R 21) P15 T hX15
    (hsteps 15 (by decide) (by decide))
    (hsteps 16 (by decide) (by decide))
    (hsteps 17 (by decide) (by decide))
    (hsteps 18 (by decide) (by decide))
    (hsteps 19 (by decide) (by decide))
    (hsteps 20 (by decide) (by decide))
  have hlate := fifteenth_inverse H c14
    (exitCarry P15 (lowInAt r 15)) hH hc14 hoptions.1
  have hselect := profile_selection B c11 c13 hc11 hc13 hlate.1
  have hBsmall : B≤1 := hselect.1
  have hsource := source_selection a c9 B ha hc9 hq9 rfl hBsmall
  have hDform : D=3+B := hselect.2.2.2.1
  have hHform : H=7+B := hselect.2.2.2.2
  have hTform : T=10+B := by
    change 2+(H+c14)/10+(H+1)%10=10+B
    rw [hHform]
    exact fifteenth_value B c14 hBsmall hc14
  have hX13final : wordAt r 13++R 13=P13++[3+B,6,5] := by
    rw [hDform] at hX13
    exact hX13
  have hX15final : wordAt r 15++R 15=P15++[10+B,4] := by
    rw [hTform] at hX15
    exact hX15
  exact ⟨B,P11,P13,P15,hBsmall,hsource.1,hsource.2,hX11,hselect.2.1,
    hX13final,hselect.2.2.1,hX15final,hlate.2⟩

#print axioms phase9_small_nine_profile
end NeutralNineCap.EightBulkPhaseNineSmallNineProfile
