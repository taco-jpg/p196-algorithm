import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.N228RootSuffixObstruction.Bridge

/-! One additional genuine phase9 coefficient5 or6 is propagated through
all six actual rows. If the actual phase15 predecessor is9 with its
required zero carry, the preceding coefficient is7 or8. -/
namespace NeutralNineCap.EightBulkPhaseNineFiveSixOneProfile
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

def MiddleOptions (I : Nat) : Prop :=
  I=4 ∨ I=5 ∨ I=6 ∨ I=7 ∨ I=8 ∨ I=9 ∨ I=11 ∨ I=12 ∨ I=13

private theorem image9 (j c : Nat) (hj : j≤1) (hc : c≤1) :
    oddTail [5+j,1,2,10,9,10,0,2] c 5=[10+2*j+c,2,5,1,0,1,1,4,10] := by
  rcases bit_options j hj with rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image10 (j c d : Nat) (hj : j≤1) (hc : c≤1) (hd : d≤1) :
    evenTail [10+2*j+c,2,5,1,0,1,1,4] d 1 0=[3+2*j+c,7,6,1,1,2,5,5] := by
  rcases bit_options j hj with rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem second_bounds (j c : Nat) (hj : j≤1) (hc : c≤1) :
    3≤3+2*j+c ∧ 3+2*j+c≤6 := by omega

private theorem image11 (G c : Nat) (hlo : 3≤G) (hhi : G≤6) (hc : c≤1) :
    oddTail [G,7,6,1,1,2,5] c 5=[2*G+c,14,12,2,2,4,10,10] := by
  have hx : G=3 ∨ G=4 ∨ G=5 ∨ G=6 := by omega
  rcases hx with rfl|rfl|rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem third_bounds (G c : Nat) (hlo : 3≤G) (hhi : G≤6) (hc : c≤1) :
    6≤2*G+c ∧ 2*G+c≤13 := by omega

private theorem image12 (H c : Nat) (hlo : 6≤H) (hhi : H≤13) (hc : c≤1) :
    evenTail [H,14,12,2,2,4,10] c 1 0=[4+(H+c)/10+(H+1)%10,8,5,4,6,5,2] := by
  have hx : H=6 ∨ H=7 ∨ H=8 ∨ H=9 ∨ H=10 ∨ H=11 ∨ H=12 ∨ H=13 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem middle_options (H c : Nat) (hlo : 6≤H) (hhi : H≤13) (hc : c≤1) :
    MiddleOptions (4+(H+c)/10+(H+1)%10) := by
  unfold MiddleOptions
  have hx : H=6 ∨ H=7 ∨ H=8 ∨ H=9 ∨ H=10 ∨ H=11 ∨ H=12 ∨ H=13 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> decide

private theorem middle_bounds (I : Nat) (hI : MiddleOptions I) : 4≤I ∧ I≤13 := by
  rcases hI with h|h|h|h|h|h|h|h|h <;> omega

private theorem image13 (I c : Nat) (hlo : 4≤I) (hhi : I≤13) (hc : c≤1) :
    oddTail [I,8,5,4,6,5] c 2=[(I+c)%10+I%10,16+(I+c)/10,10,8,12,10,4] := by
  have hx : I=4 ∨ I=5 ∨ I=6 ∨ I=7 ∨ I=8 ∨ I=9 ∨ I=10 ∨ I=11 ∨ I=12 ∨ I=13 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem quotient_bound (I c : Nat) (hI : I≤13) (hc : c≤1) :
    (I+c)/10≤1 := by omega

private theorem image14 (Z q c : Nat) (hZ : Z≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [Z,16+q,10,8,12,10] c 0 4=
      [6+q+(Z+c)/10+(Z+1)%10,8+q,9,11,4,5] := by
  have hz : Z=0 ∨ Z=1 ∨ Z=2 ∨ Z=3 ∨ Z=4 ∨ Z=5 ∨ Z=6 ∨ Z=7 ∨ Z=8 ∨ Z=9 ∨ Z=10 ∨ Z=11 ∨ Z=12 ∨ Z=13 ∨ Z=14 ∨ Z=15 ∨ Z=16 ∨ Z=17 ∨ Z=18 := by omega
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options q hq with rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem nine_quotient (q : Nat) (h : 9=8+q) : q=1 := by omega

private theorem prefix_zero_bound (A c : Nat) (h : (A+c)/10=0) : A≤9 := by omega

private theorem upper_middle_options (I c : Nat) (hI : MiddleOptions I) (hc : c≤1)
    (hq : (I+c)/10=1) : I=9 ∨ I=11 ∨ I=12 ∨ I=13 := by
  rcases hI with h|h|h|h|h|h|h|h|h <;> omega

private theorem small_nine_output (I c d : Nat)
    (hI : I=9 ∨ I=11 ∨ I=12 ∨ I=13) (hc : c≤1) (hd : d≤1)
    (hq : (I+c)/10=1)
    (hsmall : 6+(I+c)/10+(((I+c)%10+I%10)+d)/10+((I+c)%10+I%10+1)%10≤9) :
    (6+(I+c)/10+(((I+c)%10+I%10)+d)/10+((I+c)%10+I%10+1)%10=7) ∨
    (6+(I+c)/10+(((I+c)%10+I%10)+d)/10+((I+c)%10+I%10+1)%10=8) := by
  rcases hI with rfl|rfl|rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> omega

def ForwardProfile (r : Nat) (X : Nat → List Nat) (N : List Nat) (j : Nat) : Prop :=
  ∃ P10 P11 P12 P13 P14 P15 : List Nat,
  ∃ F G H I Z q A c9 c11 c12 c13 c14 : Nat,
    c9=exitCarry N (lowInAt r 9) ∧
    c11=exitCarry P11 (lowInAt r 11) ∧ c12=exitCarry P12 (lowInAt r 12) ∧
    c13=exitCarry P13 (lowInAt r 13) ∧ c14=exitCarry P14 (lowInAt r 14) ∧
    c9≤1 ∧ c11≤1 ∧ c12≤1 ∧ c13≤1 ∧ c14≤1 ∧
    F=10+2*j+c9 ∧ G=3+2*j+c9 ∧ H=2*G+c11 ∧
    I=4+(H+c12)/10+(H+1)%10 ∧ Z=(I+c13)%10+I%10 ∧ q=(I+c13)/10 ∧
    A=6+q+(Z+c14)/10+(Z+1)%10 ∧ MiddleOptions I ∧
    X 10=P10++[F,2,5,1,0,1,1,4] ∧
    X 11=P11++[G,7,6,1,1,2,5] ∧
    X 12=P12++[H,14,12,2,2,4,10] ∧
    X 13=P13++[I,8,5,4,6,5] ∧
    X 14=P14++[Z,16+q,10,8,12,10] ∧
    X 15=P15++[A,8+q,9,11,4]

theorem phase9_five_six_one_profile
    (r : Nat) (X : Nat → List Nat) (N : List Nat) (j : Nat) (hj : j≤1)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (X t) (X (t+1)))
    (hrow9 : X 9=N++[5+j,1,2,10,9,10,0,2]) : ForwardProfile r X N j := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h9' : Accept (rightFrameAtCut r 9) (N++[5+j,1,2,10,9,10,0,2]) (X 10) := by
    rw [←hrow9]
    exact h9
  let c9 := exitCarry N (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound r 9 N [5+j,1,2,10,9,10,0,2] (X 10) h9'
  let F := 10+2*j+c9
  let G := 3+2*j+c9
  have hGb : 3≤G ∧ G≤6 := second_bounds j c9 hj hc9
  have hw9 := existingCorridorAdvanceWindow9 r (N++[5+j,1,2,10,9,10,0,2]) (X 10) h9'
  obtain ⟨P10,hs9⟩ := odd_window_split N [5+j,1,2,10,9,10,0,2] (lowInAt r 9) 5
  have hX10 : X 10=P10++[F,2,5,1,0,1,1,4] := by
    have hh := hs9.symm.trans hw9
    change P10++oddTail [5+j,1,2,10,9,10,0,2] c9 5=X 10++[10] at hh
    rw [image9 j c9 hj hc9] at hh
    have he : (P10++[F,2,5,1,0,1,1,4])++[10]=X 10++[10] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h10 := hsteps 10 (by decide) (by decide)
  have h10' : Accept (rightFrameAtCut r 10) (P10++[F,2,5,1,0,1,1,4]) (X 11) := by
    rw [←hX10]
    exact h10
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound r 10 P10 [F,2,5,1,0,1,1,4] (X 11) h10'
  have hw10 := existingCorridorMiddleWindow10 r (P10++[F,2,5,1,0,1,1,4]) (X 11) h10'
  obtain ⟨P11,hs10⟩ := even_window_split P10 [2,5,1,0,1,1,4] F
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : X 11=P11++[G,7,6,1,1,2,5] := by
    have hh := hs10.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [F,2,5,1,0,1,1,4] (c10) 1 0=X 11++[5] at hh
    rw [image10 j c9 c10 hj hc9 hc10] at hh
    have he : (P11++[G,7,6,1,1,2,5])++[5]=X 11++[5] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h11 := hsteps 11 (by decide) (by decide)
  have h11' : Accept (rightFrameAtCut r 11) (P11++[G,7,6,1,1,2,5]) (X 12) := by
    rw [←hX11]
    exact h11
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound r 11 P11 [G,7,6,1,1,2,5] (X 12) h11'
  let H := 2*G+c11
  have hHb : 6≤H ∧ H≤13 := third_bounds G c11 hGb.1 hGb.2 hc11
  have hw11 := existingCorridorMiddleWindow11 r (P11++[G,7,6,1,1,2,5]) (X 12) h11'
  obtain ⟨P12,hs11⟩ := odd_window_split P11 [G,7,6,1,1,2,5] (lowInAt r 11) 5
  have hX12 : X 12=P12++[H,14,12,2,2,4,10] := by
    have hh := hs11.symm.trans hw11
    change P12++oddTail [G,7,6,1,1,2,5] (c11) 5=X 12++[10] at hh
    rw [image11 G c11 hGb.1 hGb.2 hc11] at hh
    have he : (P12++[H,14,12,2,2,4,10])++[10]=X 12++[10] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h12 := hsteps 12 (by decide) (by decide)
  have h12' : Accept (rightFrameAtCut r 12) (P12++[H,14,12,2,2,4,10]) (X 13) := by
    rw [←hX12]
    exact h12
  let c12 := exitCarry P12 (lowInAt r 12)
  have hc12 : c12≤1 := prefix_bound r 12 P12 [H,14,12,2,2,4,10] (X 13) h12'
  let I := 4+(H+c12)/10+(H+1)%10
  have hIoptions : MiddleOptions I := middle_options H c12 hHb.1 hHb.2 hc12
  have hIb : 4≤I ∧ I≤13 := middle_bounds I hIoptions
  have hw12 := existingCorridorMiddleWindow12 r (P12++[H,14,12,2,2,4,10]) (X 13) h12'
  obtain ⟨P13,hs12⟩ := even_window_split P12 [14,12,2,2,4,10] H
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hX13 : X 13=P13++[I,8,5,4,6,5] := by
    have hh := hs12.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [H,14,12,2,2,4,10] (c12) 1 0=X 13++[2] at hh
    rw [image12 H c12 hHb.1 hHb.2 hc12] at hh
    have he : (P13++[I,8,5,4,6,5])++[2]=X 13++[2] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h13 := hsteps 13 (by decide) (by decide)
  have h13' : Accept (rightFrameAtCut r 13) (P13++[I,8,5,4,6,5]) (X 14) := by
    rw [←hX13]
    exact h13
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := prefix_bound r 13 P13 [I,8,5,4,6,5] (X 14) h13'
  let q := (I+c13)/10
  have hqb : q≤1 := quotient_bound I c13 hIb.2 hc13
  let Z := (I+c13)%10+I%10
  have hw13 := window13 r (P13++[I,8,5,4,6,5]) (X 14) h13'
  obtain ⟨P14,hs13⟩ := odd_window_split P13 [I,8,5,4,6,5] (lowInAt r 13) 2
  have hX14 : X 14=P14++[Z,16+q,10,8,12,10] := by
    have hh := hs13.symm.trans hw13
    change P14++oddTail [I,8,5,4,6,5] (c13) 2=X 14++[4] at hh
    rw [image13 I c13 hIb.1 hIb.2 hc13] at hh
    have he : (P14++[Z,16+q,10,8,12,10])++[4]=X 14++[4] := by
      simpa only [Z,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h14 := hsteps 14 (by decide) (by decide)
  have h14' : Accept (rightFrameAtCut r 14) (P14++[Z,16+q,10,8,12,10]) (X 15) := by
    rw [←hX14]
    exact h14
  have hZb : Z≤18 := h14'.1 Z (by simp)
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := prefix_bound r 14 P14 [Z,16+q,10,8,12,10] (X 15) h14'
  let A := 6+q+(Z+c14)/10+(Z+1)%10
  have hw14 := window14 r (P14++[Z,16+q,10,8,12,10]) (X 15) h14'
  obtain ⟨V15,hs14⟩ := even_window_split P14 [16+q,10,8,12,10] Z
    (lowInAt r 14) 0 4 (highAAt r 14)
  have hX15 : X 15=V15++[A,8+q,9,11,4] := by
    have hh := hs14.symm.trans hw14
    change V15++evenTail [Z,16+q,10,8,12,10] (c14) 0 4=X 15++[5] at hh
    rw [image14 Z q c14 hZb hqb hc14] at hh
    have he : (V15++[A,8+q,9,11,4])++[5]=X 15++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm

  exact ⟨P10,P11,P12,P13,P14,V15,F,G,H,I,Z,q,A,c9,c11,c12,c13,c14,
    rfl,rfl,rfl,rfl,rfl,hc9,hc11,hc12,hc13,hc14,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,hIoptions,hX10,hX11,hX12,hX13,hX14,hX15⟩

/-- If the same phase15 row has predecessor9 with its own zero carry,
the coefficient immediately before that9 is7 or8. -/
theorem phase9_five_six_one_nine_boundary
    (r : Nat) (X : Nat → List Nat) (N Q15 : List Nat) (j : Nat) (hj : j≤1)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (X t) (X (t+1)))
    (hrow9 : X 9=N++[5+j,1,2,10,9,10,0,2])
    (hrow15 : X 15=Q15++[9,9,11,4])
    (hcQ15 : exitCarry Q15 (lowInAt r 15)=0) :
    ∃ V15 : List Nat, ∃ A : Nat,
      (A=7 ∨ A=8) ∧ Q15=V15++[A] ∧ X 15=V15++[A,9,9,11,4] := by
  obtain ⟨_P10,_P11,_P12,_P13,_P14,V15,_F,_G,_H,I,Z,q,A,_c9,_c11,_c12,c13,c14,
    _hc9,_hc11,_hc12,_hc13,_hc14,_hcb9,_hcb11,_hcb12,hcb13,hcb14,
    _hF,_hG,_hH,_hI,hZ,hq,hA,hIoptions,_h10,_h11,_h12,_h13,_h14,h15⟩ :=
    phase9_five_six_one_profile r X N j hj hsteps hrow9
  have hlast : Q15++[9]=(V15++[A])++[8+q] := by
    have hh : (Q15++[9])++[9,11,4]=((V15++[A])++[8+q])++[9,11,4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow15.symm.trans h15
    exact List.append_cancel_right hh
  have hq1 : q=1 := nine_quotient q (last_cell_eq Q15 (V15++[A]) 9 (8+q) hlast)
  have hQ15 : Q15=V15++[A] := by
    have hh := hlast
    rw [hq1] at hh
    simp only [Nat.reduceAdd] at hh
    exact List.append_cancel_right hh
  have hAzero : (A+exitCarry V15 (lowInAt r 15))/10=0 := by
    have hh := hcQ15
    rw [hQ15,exit_append] at hh
    exact hh
  have hAb : A≤9 := prefix_zero_bound A (exitCarry V15 (lowInAt r 15)) hAzero
  have hIq : (I+c13)/10=1 := hq.symm.trans hq1
  have hIupper := upper_middle_options I c13 hIoptions hcb13 hIq
  have hsmall : 6+(I+c13)/10+(((I+c13)%10+I%10)+c14)/10+
      ((I+c13)%10+I%10+1)%10≤9 := by
    simpa only [hA,hq,hZ] using hAb
  have hAoptions : A=7 ∨ A=8 := by
    have hh := small_nine_output I c13 c14 hIupper hcb13 hcb14 hIq hsmall
    simpa only [hA,hq,hZ] using hh
  refine ⟨V15,A,hAoptions,hQ15,?_⟩
  simpa only [hq1,Nat.reduceAdd] using h15

#print axioms phase9_five_six_one_profile
#print axioms phase9_five_six_one_nine_boundary
end NeutralNineCap.EightBulkPhaseNineFiveSixOneProfile
