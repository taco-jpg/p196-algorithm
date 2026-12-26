import Lean.PrivateName
import P196.NeutralNineCap.EightBulkAfterSecondCrop
import P196.N228RootSuffixObstruction.Bridge
import P196.NeutralNineCap.EightBulkPhaseTwentyOneTwoFivePrefix

/-! The genuine extra16 before the retained late8 suffix forces
an additional interior phase17 carry. The true crop15 reverse inlet is1. -/
namespace NeutralNineCap.EightBulkPhaseFifteenSixteenEightPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSixteenEightWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))

macro "existingSixteenEightWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))

macro "existingSixteenEightWindow18" : term =>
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

private theorem crop_image (P : List Nat) (l : Nat) (hc : exitCarry P l≤1) :
    aligned (P++[16,8,9,11,4]) l 0=
      aligned P l 1++[12+exitCarry P l,18,9,2,9] := by
  rw [aligned_append]
  rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [NeutralRunInverse.aligned,digits,exitCarry,hbit]

private theorem crop_exit (P : List Nat) (l : Nat) (hc : exitCarry P l≤1) :
    exitCarry (P++[16,8,9,11,4]) l=0 := by
  rw [exit_append]
  rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [exitCarry,hbit]

private theorem crop_length_impossible (n : Nat) (h : 6=1+(8+n)) : False := by omega

private theorem crop_extended (r : Nat) (P Rs : List Nat)
    (h15 : Accept (rightFrameAtCut r 15) (P++[16,8,9,11,4]) (wordAt r 16++Rs)) :
    ∃ P16, wordAt r 16++Rs=
        P16++[12+exitCarry P (lowInAt r 15),18,9,2,9,10] ∧
      aligned P (lowInAt r 15) 1=[vPrevAt r 15]++P16 := by
  have hc := prefix_bound r 15 P [16,8,9,11,4] (wordAt r 16++Rs) h15
  have hw := crop15_window r (P++[16,8,9,11,4]) (wordAt r 16++Rs) h15
  rw [crop_exit P (lowInAt r 15) hc,crop_image P (lowInAt r 15) hc] at hw
  simp only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] at hw
  obtain ⟨P16,hX16⟩ : ∃ P16, wordAt r 16++Rs=
      P16++[12+exitCarry P (lowInAt r 15),18,9,2,9,10] := by
    cases hp : aligned P (lowInAt r 15) 1 with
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
  have hh : aligned P (lowInAt r 15) 1++
        [12+exitCarry P (lowInAt r 15),18,9,2,9,10]=
      ([vPrevAt r 15]++P16)++
        [12+exitCarry P (lowInAt r 15),18,9,2,9,10] := by
    rw [hX16] at hw
    simpa only [List.append_assoc] using hw
  exact List.append_cancel_right hh

private theorem image16 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [12+c,18,9,2,9,10] d 1 0=[12+c,8,12,12,0,2] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image17 (c e : Nat) (hc : c≤1) (he : e≤1) :
    oddTail [12+c,8,12,12,0] e 2=[4+2*c+e,18,5,5,1,4] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;> rfl

private theorem image18 (c e d : Nat) (hc : c≤1) (he : e≤1) (hd : d≤1) :
    evenTail [4+2*c+e,18,5,5,1] d 0 4=[13+2*c+e,14,10,6,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image19 (c e w : Nat) (hc : c≤1) (he : e≤1) (hw : w≤1) :
    oddTail [13+2*c+e,14,10,6] w 5=[7+4*c+2*e+w,10,1,13,10] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;>
    rcases bit_options w hw with rfl|rfl <;> rfl

private theorem last_bounds (c e w : Nat) (hc : c≤1) (he : e≤1) (hw : w≤1) :
    7≤7+4*c+2*e+w ∧ 7+4*c+2*e+w≤14 := by omega

private theorem image20 (a c : Nat) (ha7 : 7≤a) (ha14 : a≤14) (hc : c≤1) :
    evenTail [a,10,1,13] c 1 0=[(a+c)/10+(a+1)%10,2,5,5] := by
  have ha : a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 := by omega
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem zero_carry_impossible (c w d e : Nat)
    (hc : c≤1) (hw : w≤1) (hd : d≤1) (he : e≤1)
    (h : EightBulkPhaseTwentyOneTwoFivePrefix.TwoFiveOptions
      ((7+4*c+w+d)/10+(7+4*c+w+1)%10) e) : False := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options w hw with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl
  all_goals
    simp only [EightBulkPhaseTwentyOneTwoFivePrefix.TwoFiveOptions,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at h
    rcases h with h|h <;> omega

theorem phase15_sixteen_eight_prefix
    (r : Nat) (R : Nat → List Nat) (P Q21 : List Nat)
    (hrow15 : wordAt r 15++R 15=P++[16,8,9,11,4])
    (hrow21 : wordAt r 21++R 21=Q21++[2,5])
    (hzero21 : exitCarry Q21 (lowInAt r 21)=0)
    (hsteps : ∀ t, 15≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ P16 P17 : List Nat,
      aligned P (lowInAt r 15) 1=[vPrevAt r 15]++P16 ∧
      wordAt r 16++R 16=P16++[12+exitCarry P (lowInAt r 15),18,9,2,9,10] ∧
      wordAt r 17++R 17=P17++[12+exitCarry P (lowInAt r 15),8,12,12,0] ∧
      exitCarry P17 (lowInAt r 17)=1 := by
  have h15 := hsteps 15 (by decide) (by decide)
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h18 := hsteps 18 (by decide) (by decide)
  have h19 := hsteps 19 (by decide) (by decide)
  have h20 := hsteps 20 (by decide) (by decide)
  have h21 := hsteps 21 (by decide) (by decide)
  have h15' : Accept (rightFrameAtCut r 15) (P++[16,8,9,11,4]) (wordAt r 16++R 16) := by
    rw [←hrow15]
    exact h15
  let c := exitCarry P (lowInAt r 15)
  have hc : c≤1 := prefix_bound r 15 P [16,8,9,11,4] (wordAt r 16++R 16) h15'
  obtain ⟨P16,hrow16,hcrop15⟩ := crop_extended r P (R 16) h15'
  have h16' : Accept (rightFrameAtCut r 16) (P16++[12+c,18,9,2,9,10])
      (wordAt r 17++R 17) := by
    rw [←hrow16]
    exact h16
  let c16 := exitCarry P16 (lowInAt r 16)
  have hc16 : c16≤1 := prefix_bound r 16 P16 [12+c,18,9,2,9,10] (wordAt r 17++R 17) h16'
  have hw16 := existingSixteenEightWindow16 r (P16++[12+c,18,9,2,9,10]) (wordAt r 17++R 17) h16'
  obtain ⟨P17,hs16⟩ := even_window_split P16 [18,9,2,9,10] (12+c) (lowInAt r 16) 1 0 (highAAt r 16)
  have hrow17 : wordAt r 17++R 17=P17++[12+c,8,12,12,0] := by
    have hh := hs16.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change P17++evenTail [12+c,18,9,2,9,10] c16 1 0=(wordAt r 17++R 17)++[2] at hh
    rw [image16 c c16 hc hc16] at hh
    have he : (P17++[12+c,8,12,12,0])++[2]=(wordAt r 17++R 17)++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h17' : Accept (rightFrameAtCut r 17) (P17++[12+c,8,12,12,0]) (wordAt r 18++R 18) := by
    rw [←hrow17]
    exact h17
  let c17 := exitCarry P17 (lowInAt r 17)
  have hc17 : c17≤1 := prefix_bound r 17 P17 [12+c,8,12,12,0] (wordAt r 18++R 18) h17'
  have hw17 := existingSixteenEightWindow17 r (P17++[12+c,8,12,12,0]) (wordAt r 18++R 18) h17'
  obtain ⟨P18,hs17⟩ := odd_window_split P17 [12+c,8,12,12,0] (lowInAt r 17) 2
  have hrow18 : wordAt r 18++R 18=P18++[4+2*c+c17,18,5,5,1] := by
    have hh := hs17.symm.trans hw17
    change P18++oddTail [12+c,8,12,12,0] c17 2=(wordAt r 18++R 18)++[4] at hh
    rw [image17 c c17 hc hc17] at hh
    have he : (P18++[4+2*c+c17,18,5,5,1])++[4]=(wordAt r 18++R 18)++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h18' : Accept (rightFrameAtCut r 18) (P18++[4+2*c+c17,18,5,5,1]) (wordAt r 19++R 19) := by
    rw [←hrow18]
    exact h18
  let c18 := exitCarry P18 (lowInAt r 18)
  have hc18 : c18≤1 := prefix_bound r 18 P18 [4+2*c+c17,18,5,5,1] (wordAt r 19++R 19) h18'
  have hw18 := existingSixteenEightWindow18 r (P18++[4+2*c+c17,18,5,5,1]) (wordAt r 19++R 19) h18'
  obtain ⟨P19,hs18⟩ := even_window_split P18 [18,5,5,1] (4+2*c+c17)
    (lowInAt r 18) 0 4 (highAAt r 18)
  have hrow19 : wordAt r 19++R 19=P19++[13+2*c+c17,14,10,6] := by
    have hh := hs18.symm.trans hw18
    change P19++evenTail [4+2*c+c17,18,5,5,1] c18 0 4=(wordAt r 19++R 19)++[5] at hh
    rw [image18 c c17 c18 hc hc17 hc18] at hh
    have he : (P19++[13+2*c+c17,14,10,6])++[5]=(wordAt r 19++R 19)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h19' : Accept (rightFrameAtCut r 19) (P19++[13+2*c+c17,14,10,6]) (wordAt r 20++R 20) := by
    rw [←hrow19]
    exact h19
  let c19 := exitCarry P19 (lowInAt r 19)
  have hc19 : c19≤1 := prefix_bound r 19 P19 [13+2*c+c17,14,10,6] (wordAt r 20++R 20) h19'
  have hw19 := window19 r (P19++[13+2*c+c17,14,10,6]) (wordAt r 20++R 20) h19'
  obtain ⟨P20,hs19⟩ := odd_window_split P19 [13+2*c+c17,14,10,6] (lowInAt r 19) 5
  let H := 7+4*c+2*c17+c19
  have hH := last_bounds c c17 c19 hc hc17 hc19
  have hrow20 : wordAt r 20++R 20=P20++[H,10,1,13] := by
    have hh := hs19.symm.trans hw19
    change P20++oddTail [13+2*c+c17,14,10,6] c19 5=(wordAt r 20++R 20)++[10] at hh
    rw [image19 c c17 c19 hc hc17 hc19] at hh
    have he : (P20++[H,10,1,13])++[10]=(wordAt r 20++R 20)++[10] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h20' : Accept (rightFrameAtCut r 20) (P20++[H,10,1,13]) (wordAt r 21++R 21) := by
    rw [←hrow20]
    exact h20
  let c20 := exitCarry P20 (lowInAt r 20)
  have hc20 : c20≤1 := prefix_bound r 20 P20 [H,10,1,13] (wordAt r 21++R 21) h20'
  have hw20 := window20 r (P20++[H,10,1,13]) (wordAt r 21++R 21) h20'
  obtain ⟨P21,hs20⟩ := even_window_split P20 [10,1,13] H (lowInAt r 20) 1 0 (highAAt r 20)
  let K := (H+c20)/10+(H+1)%10
  have hrow21' : wordAt r 21++R 21=P21++[K,2,5] := by
    have hh := hs20.symm.trans (by simpa only [Nat.zero_add] using hw20)
    change P21++evenTail [H,10,1,13] c20 1 0=(wordAt r 21++R 21)++[5] at hh
    rw [image20 H c20 hH.1 hH.2 hc20] at hh
    have he : (P21++[K,2,5])++[5]=(wordAt r 21++R 21)++[5] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ21 : Q21=P21++[K] := by
    have hh : Q21++[2,5]=(P21++[K])++[2,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow21.symm.trans hrow21'
    exact List.append_cancel_right hh
  have hz21 : exitCarry (P21++[K]) (lowInAt r 21)=0 := by
    rw [←hQ21]
    exact hzero21
  have h21' : Accept (rightFrameAtCut r 21) (P21++[K,2,5]) (wordAt r 22++R 22) := by
    rw [←hrow21']
    exact h21
  have hc21 : exitCarry P21 (lowInAt r 21)≤1 :=
    prefix_bound r 21 P21 [K,2,5] (wordAt r 22++R 22) h21'
  have hopts := EightBulkPhaseTwentyOneTwoFivePrefix.phase21_two_five_prefix
    r R P21 K hrow21' hz21 (fun t ht htt =>
      hsteps t (Nat.le_trans (by decide : 15≤21) ht) htt)
  have hc171 : c17=1 := by
    rcases bit_options c17 hc17 with h0|h1
    · exact False.elim (zero_carry_impossible c c19 c20
        (exitCarry P21 (lowInAt r 21)) hc hc19 hc20 hc21
        (by simpa only [K,H,h0,Nat.mul_zero,Nat.add_zero] using hopts.1))
    · exact h1
  exact ⟨P16,P17,hcrop15,hrow16,hrow17,hc171⟩

#print axioms phase15_sixteen_eight_prefix
end NeutralNineCap.EightBulkPhaseFifteenSixteenEightPrefix
