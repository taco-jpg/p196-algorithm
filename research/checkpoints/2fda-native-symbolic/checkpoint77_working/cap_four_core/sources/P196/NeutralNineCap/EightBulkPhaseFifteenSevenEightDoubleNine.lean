import Lean.PrivateName
import P196.NeutralNineCap.EightBulkAfterSecondCrop
import P196.N228RootSuffixObstruction.Bridge

/-! An actual phase15 row with [7,9,9,11,4] or [8,9,9,11,4]
forces the actual phase21 ending[3,5]. The crop15 reverse inlet1
through the first9 becomes0 only after crossing the extracted7 or8. -/
namespace NeutralNineCap.EightBulkPhaseFifteenSevenEightDoubleNine
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSevenEightDoubleNineWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingSevenEightDoubleNineWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingSevenEightDoubleNineWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private def frame19 (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩

private def frame20 (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[5]⟩

private theorem window19 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 19) X Z) :
    window X (lowInAt r 19) 0 [5+exitCarry X (lowInAt r 19)] [] [5]=Z++[10] := by
  change Accept (frame19 (lowInAt r 19)) X Z at h
  have hb := exit_bound X (lowInAt r 19) (lowInAt_le r 19) h.1
  rcases bit_options (exitCarry X (lowInAt r 19)) hb with he|he
  all_goals simpa [frameWindow,frame19,he] using h.2.2.1

private theorem window20 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 20) X Z) :
    window X (lowInAt r 20) 1 [exitCarry X (lowInAt r 20)]
      [highAAt r 20] []=Z++[5] := by
  change Accept (frame20 (lowInAt r 20) (highAAt r 20)) X Z at h
  have hb := exit_bound X (lowInAt r 20) (lowInAt_le r 20) h.1
  rcases bit_options (exitCarry X (lowInAt r 20)) hb with he|he
  all_goals simpa [frameWindow,frame20,he] using h.2.2.1

private def crop15Frame (l v : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,1,[5],[],[5],true,true,[6],[],[5],true,true,[v],[]⟩

private theorem crop15_window (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 15) X Z) :
    aligned X (lowInAt r 15) 0++[10+exitCarry X (lowInAt r 15)]=
      [vPrevAt r 15]++Z := by
  change Accept (crop15Frame (lowInAt r 15) (vPrevAt r 15)) X Z at h
  have hb := exit_bound X (lowInAt r 15) (lowInAt_le r 15) h.1
  have he : exitCarry X (lowInAt r 15)=0 ∨ exitCarry X (lowInAt r 15)=1 := by omega
  have hw : window X (lowInAt r 15) 0 [5+exitCarry X (lowInAt r 15)] [] [5]=
      [vPrevAt r 15]++Z := by
    rcases he with he|he
    all_goals simpa [frameWindow,crop15Frame,he] using h.2.2.1
  rw [odd_window] at hw
  have hs : (5+exitCarry X (lowInAt r 15))+5=10+exitCarry X (lowInAt r 15) := by omega
  simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,hs] using hw

private theorem crop_image (P : List Nat) (A l : Nat)
    (hA : A=7 ∨ A=8) (hc : exitCarry P l≤1) :
    aligned (P++[A,9,9,11,4]) l 0=
      aligned P l 0++[2*A+exitCarry P l+1,9,9,2,9] := by
  rw [aligned_append]
  rcases hA with rfl|rfl <;>
    rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [NeutralRunInverse.aligned,digits,exitCarry,hbit]

private theorem crop_exit (P : List Nat) (A l : Nat)
    (hA : A=7 ∨ A=8) (hc : exitCarry P l≤1) :
    exitCarry (P++[A,9,9,11,4]) l=0 := by
  rw [exit_append]
  rcases hA with rfl|rfl <;>
    rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [exitCarry,hbit]

private theorem crop_length_impossible (n : Nat) (h : 6=1+(8+n)) : False := by omega

private theorem crop_extended (r : Nat) (P Rs : List Nat) (A : Nat)
    (hA : A=7 ∨ A=8)
    (h15 : Accept (rightFrameAtCut r 15) (P++[A,9,9,11,4]) (wordAt r 16++Rs)) :
    ∃ P16, wordAt r 16++Rs=
        P16++[2*A+exitCarry P (lowInAt r 15)+1,9,9,2,9,10] ∧
      aligned P (lowInAt r 15) 0=[vPrevAt r 15]++P16 := by
  have hc := prefix_bound r 15 P [A,9,9,11,4] (wordAt r 16++Rs) h15
  have hw := crop15_window r (P++[A,9,9,11,4]) (wordAt r 16++Rs) h15
  rw [crop_exit P A (lowInAt r 15) hA hc,crop_image P A (lowInAt r 15) hA hc] at hw
  simp only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] at hw
  obtain ⟨P16,hX16⟩ : ∃ P16, wordAt r 16++Rs=
      P16++[2*A+exitCarry P (lowInAt r 15)+1,9,9,2,9,10] := by
    cases hp : aligned P (lowInAt r 15) 0 with
    | nil =>
      have hl := congrArg List.length hw
      have hbad : 6=1+(8+Rs.length) := by
        simpa only [hp,List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.add_comm] using hl
      exact False.elim (crop_length_impossible Rs.length hbad)
    | cons v P16 =>
      have ht := congrArg List.tail hw
      refine ⟨P16,?_⟩
      simpa only [hp,List.cons_append,List.nil_append,List.tail_cons] using ht.symm
  refine ⟨P16,hX16,?_⟩
  have hh : aligned P (lowInAt r 15) 0++
        [2*A+exitCarry P (lowInAt r 15)+1,9,9,2,9,10]=
      ([vPrevAt r 15]++P16)++
        [2*A+exitCarry P (lowInAt r 15)+1,9,9,2,9,10] := by
    rw [hX16] at hw
    simpa only [List.append_assoc] using hw
  exact List.append_cancel_right hh

private theorem first_bounds (A c : Nat) (hA : A=7 ∨ A=8) (hc : c≤1) :
    15≤2*A+c+1 ∧ 2*A+c+1≤18 := by
  rcases hA with rfl|rfl <;> omega

private theorem high_mod_bounds (x : Nat) (hx1 : 15≤x) (hx2 : x≤18) :
    5≤x%10 ∧ x%10≤8 := by omega

private theorem next_bounds (x c : Nat) (hx1 : 5≤x) (hx2 : x≤8) (hc : c≤1) :
    11≤2*x+c+1 ∧ 2*x+c+1≤18 := by omega

private theorem low_mod_bounds (x : Nat) (hx1 : 11≤x) (hx2 : x≤18) :
    1≤x%10 ∧ x%10≤8 := by omega

private theorem last_bounds (x c : Nat) (hx1 : 1≤x) (hx2 : x≤8) (hc : c≤1) :
    3≤2*x+c+1 ∧ 2*x+c+1≤18 := by omega

private theorem image16 (H c : Nat) (hlo : 15≤H) (hhi : H≤18) (hc : c≤1) :
    evenTail [H,9,9,2,9,10] c 1 0=[H%10,9,12,12,0,2] := by
  have hx : H=15 ∨ H=16 ∨ H=17 ∨ H=18 := by omega
  rcases hx with rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image17 (G c : Nat) (hlo : 5≤G) (hhi : G≤8) (hc : c≤1) :
    oddTail [G,9,12,12,0] c 2=[2*G+c+1,9,5,5,1,4] := by
  have hx : G=5 ∨ G=6 ∨ G=7 ∨ G=8 := by omega
  rcases hx with rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image18 (F c : Nat) (hlo : 11≤F) (hhi : F≤18) (hc : c≤1) :
    evenTail [F,9,5,5,1] c 0 4=[F%10,15,10,6,5] := by
  have hx : F=11 ∨ F=12 ∨ F=13 ∨ F=14 ∨ F=15 ∨ F=16 ∨ F=17 ∨ F=18 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image19 (E c : Nat) (hlo : 1≤E) (hhi : E≤8) (hc : c≤1) :
    oddTail [E,15,10,6] c 5=[2*E+c+1,11,1,13,10] := by
  have hx : E=1 ∨ E=2 ∨ E=3 ∨ E=4 ∨ E=5 ∨ E=6 ∨ E=7 ∨ E=8 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image20 (D c : Nat) (hlo : 3≤D) (hhi : D≤18) (hc : c≤1) :
    evenTail [D,11,1,13] c 1 0=[1+(D+c)/10+(D+1)%10,3,5,5] := by
  have hx : D=3 ∨ D=4 ∨ D=5 ∨ D=6 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=10 ∨ D=11 ∨ D=12 ∨ D=13 ∨ D=14 ∨ D=15 ∨ D=16 ∨ D=17 ∨ D=18 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

/-- This is one six-edge actual profile, including the reduced reverse inlet
at crop15 and the actual shorter-prefix carries used by F,D,K. -/
def ForwardProfile (r : Nat) (R : Nat → List Nat) (P : List Nat) (A : Nat) : Prop :=
  ∃ P16 P17 P18 P19 P20 P21 : List Nat, ∃ H G F E D K : Nat,
    H=2*A+exitCarry P (lowInAt r 15)+1 ∧ G=H%10 ∧
    F=2*G+exitCarry P17 (lowInAt r 17)+1 ∧ E=F%10 ∧
    D=2*E+exitCarry P19 (lowInAt r 19)+1 ∧
    K=1+(D+exitCarry P20 (lowInAt r 20))/10+(D+1)%10 ∧
    15≤H ∧ H≤18 ∧ 5≤G ∧ G≤8 ∧ 11≤F ∧ F≤18 ∧ 1≤E ∧ E≤8 ∧ 3≤D ∧ D≤18 ∧
    aligned P (lowInAt r 15) 0=[vPrevAt r 15]++P16 ∧
    wordAt r 16++R 16=P16++[H,9,9,2,9,10] ∧
    wordAt r 17++R 17=P17++[G,9,12,12,0] ∧
    wordAt r 18++R 18=P18++[F,9,5,5,1] ∧
    wordAt r 19++R 19=P19++[E,15,10,6] ∧
    wordAt r 20++R 20=P20++[D,11,1,13] ∧
    wordAt r 21++R 21=P21++[K,3,5]

theorem phase15_seven_eight_double_nine_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (A : Nat)
    (hA : A=7 ∨ A=8)
    (hrow15 : wordAt r 15++R 15=P++[A,9,9,11,4])
    (hsteps : ∀ t, 15≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ForwardProfile r R P A := by
  have he15 := hsteps 15 (by decide) (by decide)
  have he16 := hsteps 16 (by decide) (by decide)
  have he17 := hsteps 17 (by decide) (by decide)
  have he18 := hsteps 18 (by decide) (by decide)
  have he19 := hsteps 19 (by decide) (by decide)
  have he20 := hsteps 20 (by decide) (by decide)
  have h15' : Accept (rightFrameAtCut r 15) (P++[A,9,9,11,4]) (wordAt r 16++R 16) := by
    rw [←hrow15]
    exact he15
  let c15 := exitCarry P (lowInAt r 15)
  have hc15 : c15≤1 := prefix_bound r 15 P [A,9,9,11,4] (wordAt r 16++R 16) h15'
  let H := 2*A+c15+1
  have hHb : 15≤H ∧ H≤18 := first_bounds A c15 hA hc15
  obtain ⟨P16,hX16,hcrop⟩ := crop_extended r P (R 16) A hA h15'
  change wordAt r 16++R 16=P16++[H,9,9,2,9,10] at hX16
  have h16' : Accept (rightFrameAtCut r 16) (P16++[H,9,9,2,9,10])
      (wordAt r 17++R 17) := by
    rw [←hX16]
    exact he16
  let c16 := exitCarry P16 (lowInAt r 16)
  have hc16 : c16≤1 := prefix_bound r 16 P16 [H,9,9,2,9,10] (wordAt r 17++R 17) h16'
  let G := H%10
  have hGb : 5≤G ∧ G≤8 := high_mod_bounds H hHb.1 hHb.2
  have hw16 := existingSevenEightDoubleNineWindow16 r (P16++[H,9,9,2,9,10])
    (wordAt r 17++R 17) h16'
  obtain ⟨P17,hs16⟩ := even_window_split P16 [9,9,2,9,10] H
    (lowInAt r 16) 1 0 (highAAt r 16)
  have hX17 : wordAt r 17++R 17=P17++[G,9,12,12,0] := by
    have hh := hs16.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change P17++evenTail [H,9,9,2,9,10] c16 1 0=(wordAt r 17++R 17)++[2] at hh
    rw [image16 H c16 hHb.1 hHb.2 hc16] at hh
    have he : (P17++[G,9,12,12,0])++[2]=(wordAt r 17++R 17)++[2] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h17' : Accept (rightFrameAtCut r 17) (P17++[G,9,12,12,0])
      (wordAt r 18++R 18) := by
    rw [←hX17]
    exact he17
  let c17 := exitCarry P17 (lowInAt r 17)
  have hc17 : c17≤1 := prefix_bound r 17 P17 [G,9,12,12,0] (wordAt r 18++R 18) h17'
  let F := 2*G+c17+1
  have hFb : 11≤F ∧ F≤18 := next_bounds G c17 hGb.1 hGb.2 hc17
  have hw17 := existingSevenEightDoubleNineWindow17 r (P17++[G,9,12,12,0])
    (wordAt r 18++R 18) h17'
  obtain ⟨P18,hs17⟩ := odd_window_split P17 [G,9,12,12,0] (lowInAt r 17) 2
  have hX18 : wordAt r 18++R 18=P18++[F,9,5,5,1] := by
    have hh := hs17.symm.trans hw17
    change P18++oddTail [G,9,12,12,0] c17 2=(wordAt r 18++R 18)++[4] at hh
    rw [image17 G c17 hGb.1 hGb.2 hc17] at hh
    have he : (P18++[F,9,5,5,1])++[4]=(wordAt r 18++R 18)++[4] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h18' : Accept (rightFrameAtCut r 18) (P18++[F,9,5,5,1])
      (wordAt r 19++R 19) := by
    rw [←hX18]
    exact he18
  let c18 := exitCarry P18 (lowInAt r 18)
  have hc18 : c18≤1 := prefix_bound r 18 P18 [F,9,5,5,1] (wordAt r 19++R 19) h18'
  let E := F%10
  have hEb : 1≤E ∧ E≤8 := low_mod_bounds F hFb.1 hFb.2
  have hw18 := existingSevenEightDoubleNineWindow18 r (P18++[F,9,5,5,1])
    (wordAt r 19++R 19) h18'
  obtain ⟨P19,hs18⟩ := even_window_split P18 [9,5,5,1] F
    (lowInAt r 18) 0 4 (highAAt r 18)
  have hX19 : wordAt r 19++R 19=P19++[E,15,10,6] := by
    have hh := hs18.symm.trans hw18
    change P19++evenTail [F,9,5,5,1] c18 0 4=(wordAt r 19++R 19)++[5] at hh
    rw [image18 F c18 hFb.1 hFb.2 hc18] at hh
    have he : (P19++[E,15,10,6])++[5]=(wordAt r 19++R 19)++[5] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h19' : Accept (rightFrameAtCut r 19) (P19++[E,15,10,6])
      (wordAt r 20++R 20) := by
    rw [←hX19]
    exact he19
  let c19 := exitCarry P19 (lowInAt r 19)
  have hc19 : c19≤1 := prefix_bound r 19 P19 [E,15,10,6] (wordAt r 20++R 20) h19'
  let D := 2*E+c19+1
  have hDb : 3≤D ∧ D≤18 := last_bounds E c19 hEb.1 hEb.2 hc19
  have hw19 := window19 r (P19++[E,15,10,6]) (wordAt r 20++R 20) h19'
  obtain ⟨P20,hs19⟩ := odd_window_split P19 [E,15,10,6] (lowInAt r 19) 5
  have hX20 : wordAt r 20++R 20=P20++[D,11,1,13] := by
    have hh := hs19.symm.trans hw19
    change P20++oddTail [E,15,10,6] c19 5=(wordAt r 20++R 20)++[10] at hh
    rw [image19 E c19 hEb.1 hEb.2 hc19] at hh
    have he : (P20++[D,11,1,13])++[10]=(wordAt r 20++R 20)++[10] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h20' : Accept (rightFrameAtCut r 20) (P20++[D,11,1,13])
      (wordAt r 21++R 21) := by
    rw [←hX20]
    exact he20
  let c20 := exitCarry P20 (lowInAt r 20)
  have hc20 : c20≤1 := prefix_bound r 20 P20 [D,11,1,13] (wordAt r 21++R 21) h20'
  let K := 1+(D+c20)/10+(D+1)%10
  have hw20 := window20 r (P20++[D,11,1,13]) (wordAt r 21++R 21) h20'
  obtain ⟨P21,hs20⟩ := even_window_split P20 [11,1,13] D
    (lowInAt r 20) 1 0 (highAAt r 20)
  have hX21 : wordAt r 21++R 21=P21++[K,3,5] := by
    have hh := hs20.symm.trans (by simpa only [Nat.zero_add] using hw20)
    change P21++evenTail [D,11,1,13] c20 1 0=(wordAt r 21++R 21)++[5] at hh
    rw [image20 D c20 hDb.1 hDb.2 hc20] at hh
    have he : (P21++[K,3,5])++[5]=(wordAt r 21++R 21)++[5] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  exact ⟨P16,P17,P18,P19,P20,P21,H,G,F,E,D,K,
    rfl,rfl,rfl,rfl,rfl,rfl,hHb.1,hHb.2,hGb.1,hGb.2,hFb.1,hFb.2,hEb.1,hEb.2,hDb.1,hDb.2,
    hcrop,hX16,hX17,hX18,hX19,hX20,hX21⟩

/-- Any separately named actual phase21 penultimate coefficient is3. -/
theorem phase15_seven_eight_double_nine_terminal
    (r : Nat) (R : Nat → List Nat) (P P21 : List Nat) (A a : Nat)
    (hA : A=7 ∨ A=8)
    (hrow15 : wordAt r 15++R 15=P++[A,9,9,11,4])
    (hsteps : ∀ t, 15≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1)))
    (hrow21 : wordAt r 21++R 21=P21++[a,5]) : a=3 := by
  obtain ⟨_P16,_P17,_P18,_P19,_P20,V21,_H,_G,_F,_E,_D,K,
    _hH,_hG,_hF,_hE,_hD,_hK,_Hb1,_Hb2,_Gb1,_Gb2,_Fb1,_Fb2,_Eb1,_Eb2,_Db1,_Db2,
    _hcrop,_h16,_h17,_h18,_h19,_h20,h21⟩ :=
    phase15_seven_eight_double_nine_profile r R P A hA hrow15 hsteps
  have hh : (P21++[a])++[5]=((V21++[K])++[3])++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow21.symm.trans h21
  have he := congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right hh)
  simpa only [List.getLastD_concat] using he

#print axioms phase15_seven_eight_double_nine_profile
#print axioms phase15_seven_eight_double_nine_terminal
end NeutralNineCap.EightBulkPhaseFifteenSevenEightDoubleNine
