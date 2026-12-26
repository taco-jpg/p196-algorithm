import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkSecondCropPredecessor
import P196.N228RootSuffixObstruction.Bridge

/-! The actual phase9 suffix [10,10,0,2] cannot continue through the
second moving crop. The ten original edges are retained, and every
scalar carry is the exit of its displayed actual full-row prefix. -/
namespace NeutralNineCap.EightBulkPhaseNineTwoTensObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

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

private theorem image9 (c : Nat) (hc : c≤1) :
    oddTail [10,10,0,2] c 5=[1+c,1,1,4,10] := by
  have hd : (10+c)/10=1 := by omega
  have hm : (10+c)%10=c := by omega
  have hcd : c/10=0 := Nat.div_eq_of_lt (by omega)
  have hcm : c%10=c := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hcd,hcm,Nat.add_comm]

private theorem image10 (a c : Nat) (ha : a≤2) (hc : c≤1) :
    evenTail [a,1,1,4] c 1 0=[1+a,2,5,5] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image11 (a c : Nat) (ha : a≤3) (hc : c≤1) :
    oddTail [a,2,5] c 5=[2*a+c,4,10,10] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
  have he : a+c+a=2*a+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,ham,he]

private theorem image12 (a c : Nat) (ha : a≤7) (hc : c≤1) :
    evenTail [a,4,10] c 1 0=[4+a,5,2] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image13 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    oddTail [a,5] c 2=[(a+c)%10+a%10,10+(a+c)/10,4] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (5+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(a+c)/10)%10=5+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  have he : (5+(a+c)/10)+5=10+(a+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,he]

private theorem image14 (a q c : Nat) (ha : a≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [a,10+q] c 0 4=
      [q+(a+c)/10+(a+1)%10,5+q] := by
  have hqa : (a+c)/10≤1 := by omega
  have hd : (10+q+(a+c)/10)/10=1 := by omega
  have hm : (10+q+(a+c)/10)%10=q+(a+c)/10 := by omega
  have hrd : (10+q)/10=1 := by omega
  have hrm : (10+q)%10=q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hrd,hrm]

private theorem first_bound (c : Nat) (hc : c≤1) : 1+c≤2 := by omega
private theorem second_bound (c : Nat) (hc : c≤1) : 1+(1+c)≤3 := by omega
private theorem third_bound (c d : Nat) (hc : c≤1) (hd : d≤1) :
    2*(1+(1+c))+d≤7 := by omega
private theorem fourth_lower (c d : Nat) : 8≤4+(2*(1+(1+c))+d) := by omega
private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega
private theorem fifth_reset (q : Nat) (h : 5+q=5) : q=0 := by omega

private theorem doubled_lower (a c : Nat) (ha : 8≤a)
    (hq : (a+c)/10=0) : 16≤(a+c)%10+a%10 := by
  have hs : a+c<10 := by omega
  have hl : a<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hl]
  omega

private theorem large_terminal_impossible (a c : Nat)
    (ha : 16≤a) (hb : a≤18) (hc : c≤1)
    (h : (a+c)/10+(a+1)%10=2 ∨
      (a+c)/10+(a+1)%10=4 ∨
      (a+c)/10+(a+1)%10=6) : False := by
  have hd : (a+c)/10=1 := by omega
  have hm : (a+1)%10=a-9 := by omega
  rw [hd,hm] at h
  rcases h with h2|h4|h6 <;> omega

/-- An actual phase9 double-ten, zero-two suffix is incompatible with
the original second-crop terminal law. Every edge is at the same cut. -/
theorem phase9_double_ten_zero_two_impossible (r : Nat)
    (R9 R10 R11 R12 R13 R14 R15 R16 R17 R18 R19 P9 : List Nat)
    (hroot : wordAt r 9++R9=P9++[10,10,0,2])
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15))
    (h15 : Accept (rightFrameAtCut r 15) (wordAt r 15++R15) (wordAt r 16++R16))
    (h16 : Accept (rightFrameAtCut r 16) (wordAt r 16++R16) (wordAt r 17++R17))
    (h17 : Accept (rightFrameAtCut r 17) (wordAt r 17++R17) (wordAt r 18++R18))
    (h18 : Accept (rightFrameAtCut r 18) (wordAt r 18++R18) (wordAt r 19++R19)) :
    False := by
  have h9' : Accept (rightFrameAtCut r 9) (P9++[10,10,0,2]) (wordAt r 10++R10) := by
    rw [←hroot]
    exact h9
  let c9 := exitCarry P9 (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound r 9 P9 [10,10,0,2] (wordAt r 10++R10) h9'
  let A := 1+c9
  have hA : A≤2 := first_bound c9 hc9
  have hw9 := existingCorridorAdvanceWindow9 r (P9++[10,10,0,2])
    (wordAt r 10++R10) h9'
  obtain ⟨P10,hP10⟩ := odd_window_split P9 [10,10,0,2] (lowInAt r 9) 5
  have hX10 : wordAt r 10++R10=P10++[A,1,1,4] := by
    have hh := hP10.symm.trans hw9
    change P10++oddTail [10,10,0,2] c9 5=(wordAt r 10++R10)++[10] at hh
    rw [image9 c9 hc9] at hh
    have he : (P10++[A,1,1,4])++[10]=(wordAt r 10++R10)++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h10' : Accept (rightFrameAtCut r 10) (P10++[A,1,1,4]) (wordAt r 11++R11) := by
    rw [←hX10]
    exact h10
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound r 10 P10 [A,1,1,4] (wordAt r 11++R11) h10'
  let B := 1+A
  have hB : B≤3 := second_bound c9 hc9
  have hw10 := existingCorridorMiddleWindow10 r (P10++[A,1,1,4])
    (wordAt r 11++R11) h10'
  obtain ⟨P11,hP11⟩ := even_window_split P10 [1,1,4] A
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : wordAt r 11++R11=P11++[B,2,5] := by
    have hh := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [A,1,1,4] c10 1 0=(wordAt r 11++R11)++[5] at hh
    rw [image10 A c10 hA hc10] at hh
    have he : (P11++[B,2,5])++[5]=(wordAt r 11++R11)++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h11' : Accept (rightFrameAtCut r 11) (P11++[B,2,5]) (wordAt r 12++R12) := by
    rw [←hX11]
    exact h11
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound r 11 P11 [B,2,5] (wordAt r 12++R12) h11'
  let C := 2*B+c11
  have hC : C≤7 := third_bound c9 c11 hc9 hc11
  have hw11 := existingCorridorMiddleWindow11 r (P11++[B,2,5])
    (wordAt r 12++R12) h11'
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [B,2,5] (lowInAt r 11) 5
  have hX12 : wordAt r 12++R12=P12++[C,4,10] := by
    have hh := hP12.symm.trans hw11
    change P12++oddTail [B,2,5] c11 5=(wordAt r 12++R12)++[10] at hh
    rw [image11 B c11 hB hc11] at hh
    have he : (P12++[C,4,10])++[10]=(wordAt r 12++R12)++[10] := by
      simpa only [C,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm

  have h12' : Accept (rightFrameAtCut r 12) (P12++[C,4,10]) (wordAt r 13++R13) := by
    rw [←hX12]
    exact h12
  let c12 := exitCarry P12 (lowInAt r 12)
  have hc12 : c12≤1 := prefix_bound r 12 P12 [C,4,10] (wordAt r 13++R13) h12'
  let D := 4+C
  have hDl : 8≤D := fourth_lower c9 c11
  have hw12 := existingCorridorMiddleWindow12 r (P12++[C,4,10])
    (wordAt r 13++R13) h12'
  obtain ⟨P13,hP13⟩ := even_window_split P12 [4,10] C
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hX13 : wordAt r 13++R13=P13++[D,5] := by
    have hh := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [C,4,10] c12 1 0=(wordAt r 13++R13)++[2] at hh
    rw [image12 C c12 hC hc12] at hh
    have he : (P13++[D,5])++[2]=(wordAt r 13++R13)++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h13' : Accept (rightFrameAtCut r 13) (P13++[D,5]) (wordAt r 14++R14) := by
    rw [←hX13]
    exact h13
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := prefix_bound r 13 P13 [D,5] (wordAt r 14++R14) h13'
  have hD : D≤18 := h13'.1 D (by simp)
  let q := (D+c13)/10
  have hq : q≤1 := quotient_bound D c13 hD hc13
  let E := (D+c13)%10+D%10
  have hw13 := window13 r (P13++[D,5]) (wordAt r 14++R14) h13'
  obtain ⟨P14,hP14⟩ := odd_window_split P13 [D,5] (lowInAt r 13) 2
  have hX14 : wordAt r 14++R14=P14++[E,10+q] := by
    have hh := hP14.symm.trans hw13
    change P14++oddTail [D,5] c13 2=(wordAt r 14++R14)++[4] at hh
    rw [image13 D c13 hD hc13] at hh
    have he : (P14++[E,10+q])++[4]=(wordAt r 14++R14)++[4] := by
      simpa only [E,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h14' : Accept (rightFrameAtCut r 14) (P14++[E,10+q]) (wordAt r 15++R15) := by
    rw [←hX14]
    exact h14
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := prefix_bound r 14 P14 [E,10+q] (wordAt r 15++R15) h14'
  have hE : E≤18 := h14'.1 E (by simp)
  let F := (E+c14)/10+(E+1)%10
  have hw14 := window14 r (P14++[E,10+q]) (wordAt r 15++R15) h14'
  obtain ⟨P15,hP15⟩ := even_window_split P14 [10+q] E
    (lowInAt r 14) 0 4 (highAAt r 14)
  have he14 : P15++[q+F,5+q]=(wordAt r 15++R15)++[5] := by
    have hh := hP15.symm.trans hw14
    change P15++evenTail [E,10+q] c14 0 4=(wordAt r 15++R15)++[5] at hh
    rw [image14 E q c14 hE hq hc14] at hh
    simpa only [F,Nat.add_assoc] using hh
  have hborder : 5+q=5 := last_cell_eq (P15++[q+F]) (wordAt r 15++R15) (5+q) 5 (by
    simpa only [List.append_assoc,List.singleton_append] using he14)
  have hq0 : q=0 := fifth_reset q hborder
  have hEl : 16≤E := doubled_lower D c13 hDl hq0
  have hX15 : wordAt r 15++R15=P15++[F] := by
    have hh : (P15++[F])++[5]=(wordAt r 15++R15)++[5] := by
      simpa only [hq0,Nat.zero_add,Nat.add_zero,List.append_assoc,List.singleton_append] using he14
    exact (List.append_cancel_right hh).symm
  have ht := EightBulkSecondCropPredecessor.second_crop_source_terminal
    r R15 R16 R17 R18 R19 P15 F hX15 h15 h16 h17 h18
  have hF : F=2 ∨ F=4 ∨ F=6 :=
    ht.elim (fun h => Or.inl h.1)
      (fun h => h.elim (fun h => Or.inr (Or.inl h.1)) (fun h => Or.inr (Or.inr h.1)))
  exact large_terminal_impossible E c14 hEl hE hc14 hF

#print axioms phase9_double_ten_zero_two_impossible
end NeutralNineCap.EightBulkPhaseNineTwoTensObstruction
