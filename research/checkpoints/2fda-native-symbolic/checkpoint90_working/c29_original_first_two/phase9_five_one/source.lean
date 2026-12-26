import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.N228RootSuffixObstruction.Bridge

/-! A genuine phase9 prefix [5,1,2,10,9,10,0,2] with zero
incoming carry forces a positive phase15 carry before its last9 pair. -/
namespace NeutralNineCap.EightBulkPhaseNineFiveOneZeroObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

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

private theorem image9 :
    oddTail [5,1,2,10,9,10,0,2] 0 5=[10,2,5,1,0,1,1,4,10] := rfl

private theorem image10 (c : Nat) (hc : c≤1) :
    evenTail [10,2,5,1,0,1,1,4] c 1 0=[3,7,6,1,1,2,5,5] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image11 (c : Nat) (hc : c≤1) :
    oddTail [3,7,6,1,1,2,5] c 5=[6+c,14,12,2,2,4,10,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image12 (a c : Nat) (ha : a≤1) (hc : c≤1) :
    evenTail [6+a,14,12,2,2,4,10] c 1 0=[11+a,8,5,4,6,5,2] := by
  rcases bit_options a ha with rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image13 (a c : Nat) (ha : a≤1) (hc : c≤1) :
    oddTail [11+a,8,5,4,6,5] c 2=[2+2*a+c,17,10,8,12,10,4] := by
  rcases bit_options a ha with rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image14 (a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1) :
    evenTail [2+2*a+b,17,10,8,12,10] c 0 4=[10+2*a+b,9,9,11,4,5] := by
  rcases bit_options a ha with rfl|rfl <;> rcases bit_options b hb with rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem positive_prefix (a b c : Nat)
    (hzero : (10+2*a+b+c)/10=0) : False := by omega

/-- The six witnesses below are prefixes of the same actual rows.
The two bits are the exits of those particular phase11 and phase13 prefixes. -/
def ForwardProfile (r : Nat) (X : Nat → List Nat) : Prop :=
  ∃ P10 P11 P12 P13 P14 P15 : List Nat, ∃ a b : Nat,
    a=exitCarry P11 (lowInAt r 11) ∧
    b=exitCarry P13 (lowInAt r 13) ∧ a≤1 ∧ b≤1 ∧
    X 10=P10++[10,2,5,1,0,1,1,4] ∧
    X 11=P11++[3,7,6,1,1,2,5] ∧
    X 12=P12++[6+a,14,12,2,2,4,10] ∧
    X 13=P13++[11+a,8,5,4,6,5] ∧
    X 14=P14++[2+2*a+b,17,10,8,12,10] ∧
    X 15=P15++[10+2*a+b,9,9,11,4]

/-- A zero carry before the displayed phase9 prefix determines all six
actual rows, including the phase15 coefficient immediately before[9,9,11,4]. -/
theorem phase9_five_one_zero_profile
    (r : Nat) (X : Nat → List Nat) (N : List Nat)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (X t) (X (t+1)))
    (hrow9 : X 9=N++[5,1,2,10,9,10,0,2])
    (hcN : exitCarry N (lowInAt r 9)=0) : ForwardProfile r X := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h9' : Accept (rightFrameAtCut r 9) (N++[5,1,2,10,9,10,0,2]) (X 10) := by
    rw [←hrow9]
    exact h9
  have hw9 := existingCorridorAdvanceWindow9 r (N++[5,1,2,10,9,10,0,2]) (X 10) h9'
  obtain ⟨P10,hs9⟩ := odd_window_split N [5,1,2,10,9,10,0,2] (lowInAt r 9) 5
  have hX10 : X 10=P10++[10,2,5,1,0,1,1,4] := by
    have hh := hs9.symm.trans hw9
    change P10++oddTail [5,1,2,10,9,10,0,2] (exitCarry N (lowInAt r 9)) 5=X 10++[10] at hh
    rw [hcN,image9] at hh
    have he : (P10++[10,2,5,1,0,1,1,4])++[10]=X 10++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h10 := hsteps 10 (by decide) (by decide)
  have h10' : Accept (rightFrameAtCut r 10) (P10++[10,2,5,1,0,1,1,4]) (X 11) := by
    rw [←hX10]
    exact h10
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound r 10 P10 [10,2,5,1,0,1,1,4] (X 11) h10'
  have hw10 := existingCorridorMiddleWindow10 r (P10++[10,2,5,1,0,1,1,4]) (X 11) h10'
  obtain ⟨P11,hs10⟩ := even_window_split P10 [2,5,1,0,1,1,4] (10)
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : X 11=P11++[3,7,6,1,1,2,5] := by
    have hh := hs10.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [10,2,5,1,0,1,1,4] (c10) 1 0=X 11++[5] at hh
    rw [image10 c10 hc10] at hh
    have he : (P11++[3,7,6,1,1,2,5])++[5]=X 11++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h11 := hsteps 11 (by decide) (by decide)
  have h11' : Accept (rightFrameAtCut r 11) (P11++[3,7,6,1,1,2,5]) (X 12) := by
    rw [←hX11]
    exact h11
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound r 11 P11 [3,7,6,1,1,2,5] (X 12) h11'
  have hw11 := existingCorridorMiddleWindow11 r (P11++[3,7,6,1,1,2,5]) (X 12) h11'
  obtain ⟨P12,hs11⟩ := odd_window_split P11 [3,7,6,1,1,2,5] (lowInAt r 11) 5
  have hX12 : X 12=P12++[6+c11,14,12,2,2,4,10] := by
    have hh := hs11.symm.trans hw11
    change P12++oddTail [3,7,6,1,1,2,5] (c11) 5=X 12++[10] at hh
    rw [image11 c11 hc11] at hh
    have he : (P12++[6+c11,14,12,2,2,4,10])++[10]=X 12++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h12 := hsteps 12 (by decide) (by decide)
  have h12' : Accept (rightFrameAtCut r 12) (P12++[6+c11,14,12,2,2,4,10]) (X 13) := by
    rw [←hX12]
    exact h12
  let c12 := exitCarry P12 (lowInAt r 12)
  have hc12 : c12≤1 := prefix_bound r 12 P12 [6+c11,14,12,2,2,4,10] (X 13) h12'
  have hw12 := existingCorridorMiddleWindow12 r (P12++[6+c11,14,12,2,2,4,10]) (X 13) h12'
  obtain ⟨P13,hs12⟩ := even_window_split P12 [14,12,2,2,4,10] (6+c11)
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hX13 : X 13=P13++[11+c11,8,5,4,6,5] := by
    have hh := hs12.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [6+c11,14,12,2,2,4,10] (c12) 1 0=X 13++[2] at hh
    rw [image12 c11 c12 hc11 hc12] at hh
    have he : (P13++[11+c11,8,5,4,6,5])++[2]=X 13++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h13 := hsteps 13 (by decide) (by decide)
  have h13' : Accept (rightFrameAtCut r 13) (P13++[11+c11,8,5,4,6,5]) (X 14) := by
    rw [←hX13]
    exact h13
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := prefix_bound r 13 P13 [11+c11,8,5,4,6,5] (X 14) h13'
  have hw13 := window13 r (P13++[11+c11,8,5,4,6,5]) (X 14) h13'
  obtain ⟨P14,hs13⟩ := odd_window_split P13 [11+c11,8,5,4,6,5] (lowInAt r 13) 2
  have hX14 : X 14=P14++[2+2*c11+c13,17,10,8,12,10] := by
    have hh := hs13.symm.trans hw13
    change P14++oddTail [11+c11,8,5,4,6,5] (c13) 2=X 14++[4] at hh
    rw [image13 c11 c13 hc11 hc13] at hh
    have he : (P14++[2+2*c11+c13,17,10,8,12,10])++[4]=X 14++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h14 := hsteps 14 (by decide) (by decide)
  have h14' : Accept (rightFrameAtCut r 14) (P14++[2+2*c11+c13,17,10,8,12,10]) (X 15) := by
    rw [←hX14]
    exact h14
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := prefix_bound r 14 P14 [2+2*c11+c13,17,10,8,12,10] (X 15) h14'
  have hw14 := window14 r (P14++[2+2*c11+c13,17,10,8,12,10]) (X 15) h14'
  obtain ⟨V15,hs14⟩ := even_window_split P14 [17,10,8,12,10] (2+2*c11+c13)
    (lowInAt r 14) 0 4 (highAAt r 14)
  have hX15 : X 15=V15++[10+2*c11+c13,9,9,11,4] := by
    have hh := hs14.symm.trans hw14
    change V15++evenTail [2+2*c11+c13,17,10,8,12,10] (c14) 0 4=X 15++[5] at hh
    rw [image14 c11 c13 c14 hc11 hc13 hc14] at hh
    have he : (V15++[10+2*c11+c13,9,9,11,4])++[5]=X 15++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  exact ⟨P10,P11,P12,P13,P14,V15,c11,c13,rfl,rfl,hc11,hc13,
    hX10,hX11,hX12,hX13,hX14,hX15⟩

/-- The final zero carry is on the genuine prefix immediately before
[9,9,11,4], so it contradicts the forced coefficient10+2*a+b. -/
theorem phase9_five_one_zero_impossible
    (r : Nat) (X : Nat → List Nat) (N P15 : List Nat)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (X t) (X (t+1)))
    (hrow9 : X 9=N++[5,1,2,10,9,10,0,2])
    (hcN : exitCarry N (lowInAt r 9)=0)
    (hrow15 : X 15=P15++[9,9,11,4])
    (hcP15 : exitCarry P15 (lowInAt r 15)=0) : False := by
  obtain ⟨_P10,_P11,_P12,_P13,_P14,V15,a,b,_ha,_hb,_hba,_hbb,
    _h10,_h11,_h12,_h13,_h14,hX15⟩ :=
    phase9_five_one_zero_profile r X N hsteps hrow9 hcN
  have hP15 : P15=V15++[10+2*a+b] := by
    have hh : P15++[9,9,11,4]=(V15++[10+2*a+b])++[9,9,11,4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow15.symm.trans hX15
    exact List.append_cancel_right hh
  have hzero : (10+2*a+b+exitCarry V15 (lowInAt r 15))/10=0 := by
    have hh := hcP15
    rw [hP15,exit_append] at hh
    exact hh
  exact positive_prefix a b (exitCarry V15 (lowInAt r 15)) hzero

#print axioms phase9_five_one_zero_profile
#print axioms phase9_five_one_zero_impossible
end NeutralNineCap.EightBulkPhaseNineFiveOneZeroObstruction
