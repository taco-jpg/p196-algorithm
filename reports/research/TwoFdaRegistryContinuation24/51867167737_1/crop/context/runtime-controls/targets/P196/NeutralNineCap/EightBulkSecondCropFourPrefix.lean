import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSecondCropPredecessor
import P196.N228RootSuffixObstruction.Bridge

/-! Extend the actual second-crop predecessor law through the genuine
phase19 odd image and phase20 even border. Carries remain attached to
the displayed original full-row prefixes. This is a necessary six-edge
restriction, not a returned-cap exclusion. -/
namespace NeutralNineCap.EightBulkSecondCropFourPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSecondFourWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingSecondFourWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingSecondFourWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

def FourPrefixOptions (a c : Nat) : Prop :=
  (a=10 ∧ c=0) ∨ (a=11 ∧ c=0) ∨
  (a=12 ∧ c=1) ∨ (a=13 ∧ c=1)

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

private theorem aligned_four (P : List Nat) (l a : Nat)
    (hq : (a+exitCarry P l)/10=1) :
    aligned (P++[a,4]) l 0=
      aligned P l (a/10)++[(a+exitCarry P l)%10+a%10,9] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem crop_length_impossible (n : Nat)
    (h : 3=1+(8+n)) : False := by omega

private theorem image16 (a c : Nat) (hr : (a+c)/10=0) :
    evenTail [a,9,10] c 1 0=[9+(a+1)%10,0,2] := by
  simp [evenTail,digits,exitCarry,hr]

private theorem image17 (a c : Nat) (hq : (a+c)/10≤1) :
    oddTail [a,0] c 2=[(a+c)%10+a%10,(a+c)/10,4] := by
  have hd : ((a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((a+c)/10)%10=(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm]

private theorem image18 (a q c : Nat) (ha : a≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [a,q] c 0 4=[q+(a+c)/10+a%10,4+q] := by
  have hp : (a+c)/10≤1 := by omega
  have hd : (q+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (q+(a+c)/10)%10=q+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hqd : q/10=0 := Nat.div_eq_of_lt (by omega)
  have hqm : q%10=q := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm,hqd,hqm]

private theorem image19 (a c : Nat) :
    oddTail [a] c 5=[(a+c)%10+a%10,10+(a+c)/10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem image20 (a c : Nat) :
    evenTail [a] c 1 0=[(a+c)/10+(a+1)%10] := by
  simp [evenTail,digits,exitCarry]

private theorem fifth_border (q : Nat) (h : 4+q=5) : q=1 := by omega

private theorem tenth_border (q : Nat) (h : 10+q=10) : q=0 := by omega

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem zero_reset_sum (a c : Nat) (hq : (a+c)/10=0) :
    (a+c)%10+a%10=2*a+c := by
  have hs : a+c<10 := by omega
  have ha : a<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha]
  omega

private theorem reset_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega

private theorem twentieth_options (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : (a+c)/10+(a+1)%10=5) : a=4 ∨ a=13 := by
  by_cases hs : a≤8
  · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : a=9
    · subst a
      rcases bit_options c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hd : (a+c)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem nineteenth_options (a c : Nat) (hc : c≤1)
    (h : 2*a+c=4 ∨ 2*a+c=13) :
    (a=2 ∧ c=0) ∨ (a=6 ∧ c=1) := by
  rcases h with h4|h13
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem eighteenth_inverse (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 1+(a+c)/10+a%10=2 ∨ 1+(a+c)/10+a%10=6) :
    a=1 ∨ a=5 ∨ a=10 ∨ a=14 := by
  by_cases hs : a≤8
  · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    rcases h with h2|h6
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · by_cases hn : a=9
    · subst a
      rcases bit_options c hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hd : (a+c)/10=1 := by omega
      have hm : a%10=a-10 := by omega
      rw [hd,hm] at h
      rcases h with h2|h6
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem seventeenth_inverse (h c : Nat) (hh : h≤9) (hc : c≤1)
    (hq : (9+(h+1)%10+c)/10=1)
    (ho : (9+(h+1)%10+c)%10+(9+(h+1)%10)%10=1 ∨
      (9+(h+1)%10+c)%10+(9+(h+1)%10)%10=5 ∨
      (9+(h+1)%10+c)%10+(9+(h+1)%10)%10=10 ∨
      (9+(h+1)%10+c)%10+(9+(h+1)%10)%10=14) :
    h=0 ∨ h=2 ∨ h=5 ∨ h=7 := by
  by_cases hn : h=9
  · subst h
    rcases bit_options c hc with rfl|rfl
    · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq
      omega
    · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at ho
      omega
  · have hs : h≤8 := by omega
    have hm : (h+1)%10=h+1 := Nat.mod_eq_of_lt (by omega)
    have hk : 9+(h+1)=10+h := by omega
    have hmod : (10+h+c)%10=h+c := by omega
    have hbmod : (10+h)%10=h := by omega
    rw [hm,hk,hmod,hbmod] at ho
    rcases ho with h1|h5|h10|h14
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem fifteenth_inverse (a c : Nat) (ha : a≤18) (hc : c≤1)
    (hq : (a+c)/10=1)
    (ho : (a+c)%10+a%10=0 ∨ (a+c)%10+a%10=2 ∨
      (a+c)%10+a%10=5 ∨ (a+c)%10+a%10=7) :
    FourPrefixOptions a c := by
  by_cases hs : a≤9
  · have ha9 : a=9 := by omega
    have hc1 : c=1 := by omega
    subst a
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at ho
    omega
  · have hm : (a+c)%10=a+c-10 := by omega
    have ham : a%10=a-10 := by omega
    rw [hm,ham] at ho
    rcases ho with h0|h2|h5|h7
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem fourth_source_carry (c : Nat)
    (h : ((4 : Nat)=2 ∧ c=0) ∨ (4=4 ∧ c=1) ∨ (4=6 ∧ c=1)) :
    c=1 := by
  rcases h with h2|h4|h6
  · exact False.elim ((by decide : ¬ ((4 : Nat)=2)) h2.1)
  · exact h4.2
  · exact False.elim ((by decide : ¬ ((4 : Nat)=6)) h6.1)

private theorem crop_four_image (r : Nat) (P R16 : List Nat) (a : Nat)
    (h15 : Accept (rightFrameAtCut r 15) (P++[a,4]) (wordAt r 16++R16))
    (hq : (a+exitCarry P (lowInAt r 15))/10=1) :
    ∃ P16, wordAt r 16++R16=
      P16++[(a+exitCarry P (lowInAt r 15))%10+a%10,9,10] := by
  have he : exitCarry (P++[a,4]) (lowInAt r 15)=0 := by
    simp only [exit_append,exitCarry,hq,Nat.reduceAdd,Nat.reduceDiv]
  have hw := crop15_window r (P++[a,4]) (wordAt r 16++R16) h15
  rw [he,aligned_four P (lowInAt r 15) a hq] at hw
  simp only [Nat.add_zero] at hw
  cases hP : aligned P (lowInAt r 15) (a/10) with
  | nil =>
    have hl := congrArg List.length hw
    have hbad : 3=1+(8+R16.length) := by
      simpa only [hP,List.length_append,List.length_cons,List.length_nil,
        wordAt_length,Nat.zero_add,Nat.reduceAdd] using hl
    exact False.elim (crop_length_impossible R16.length hbad)
  | cons v P16 =>
    refine ⟨P16,?_⟩
    have ht := congrArg List.tail hw
    simpa only [hP,List.cons_append,List.nil_append,List.tail_cons,
      List.append_assoc,List.singleton_append] using ht.symm

/-- Six actual edges, at the original spatial cut, restrict the coefficient
before the phase15 terminal4 and its same-prefix carry. The actual phase19
coefficient and carry are retained after the intervening odd image. -/
theorem phase15_four_prefix_options (r : Nat)
    (R15 R16 R17 R18 R19 R20 R21 P : List Nat) (a : Nat)
    (hroot : wordAt r 15++R15=P++[a,4])
    (h15 : Accept (rightFrameAtCut r 15) (wordAt r 15++R15) (wordAt r 16++R16))
    (h16 : Accept (rightFrameAtCut r 16) (wordAt r 16++R16) (wordAt r 17++R17))
    (h17 : Accept (rightFrameAtCut r 17) (wordAt r 17++R17) (wordAt r 18++R18))
    (h18 : Accept (rightFrameAtCut r 18) (wordAt r 18++R18) (wordAt r 19++R19))
    (h19 : Accept (rightFrameAtCut r 19) (wordAt r 19++R19) (wordAt r 20++R20))
    (h20 : Accept (rightFrameAtCut r 20) (wordAt r 20++R20) (wordAt r 21++R21)) :
    FourPrefixOptions a (exitCarry P (lowInAt r 15)) ∧
    ∃ P19 v, wordAt r 19++R19=P19++[v] ∧
      ((v=2 ∧ exitCarry P19 (lowInAt r 19)=0) ∨
       (v=6 ∧ exitCarry P19 (lowInAt r 19)=1)) := by
  have hshort : wordAt r 15++R15=(P++[a])++[4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hterminal := EightBulkSecondCropPredecessor.second_crop_source_terminal
    r R15 R16 R17 R18 R19 (P++[a]) 4 hshort h15 h16 h17 h18
  have hafter := fourth_source_carry (exitCarry (P++[a]) (lowInAt r 15)) hterminal
  let c15 := exitCarry P (lowInAt r 15)
  have hq15 : (a+c15)/10=1 := by
    simpa only [exit_append,exitCarry,c15] using hafter
  have h15' : Accept (rightFrameAtCut r 15) (P++[a,4]) (wordAt r 16++R16) := by
    rw [←hroot]
    exact h15
  have ha : a≤18 := h15'.1 a (by simp)
  have hc15 : c15≤1 := prefix_bound r 15 P [a,4] (wordAt r 16++R16) h15'
  let H := (a+c15)%10+a%10
  obtain ⟨P16,hX16⟩ := crop_four_image r P R16 a h15' hq15
  change wordAt r 16++R16=P16++[H,9,10] at hX16
  have h16' : Accept (rightFrameAtCut r 16) (P16++[H,9,10]) (wordAt r 17++R17) := by
    rw [←hX16]
    exact h16
  have h16cat : Accept (rightFrameAtCut r 16) ((P16++[H])++[9,10])
      (wordAt r 17++R17) := by
    simpa only [List.append_assoc,List.singleton_append] using h16'
  have hreset := (EightBulkAfterSecondCrop.phase16_penultimate
    r (P16++[H]) 9 (wordAt r 17++R17) (wordAt r 18++R18)
    (wordAt r 19++R19) h16cat h17 h18).2 rfl
  let c16 := exitCarry P16 (lowInAt r 16)
  have hq16 : (H+c16)/10=0 := by
    simpa only [exit_append,exitCarry,c16] using hreset
  have hH : H≤9 := reset_bound H c16 hq16
  let K := 9+(H+1)%10
  have hw16 := existingSecondFourWindow16 r (P16++[H,9,10])
    (wordAt r 17++R17) h16'
  obtain ⟨P17,hP17⟩ := even_window_split P16 [9,10] H
    (lowInAt r 16) 1 0 (highAAt r 16)
  have hX17 : wordAt r 17++R17=P17++[K,0] := by
    have hh := hP17.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change P17++evenTail [H,9,10] c16 1 0=(wordAt r 17++R17)++[2] at hh
    rw [image16 H c16 hq16] at hh
    have he : (P17++[K,0])++[2]=(wordAt r 17++R17)++[2] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h17' : Accept (rightFrameAtCut r 17) (P17++[K,0]) (wordAt r 18++R18) := by
    rw [←hX17]
    exact h17
  let c17 := exitCarry P17 (lowInAt r 17)
  have hc17 : c17≤1 := prefix_bound r 17 P17 [K,0] (wordAt r 18++R18) h17'
  have hK : K≤18 := h17'.1 K (by simp)
  let q := (K+c17)/10
  have hq : q≤1 := quotient_bound K c17 hK hc17
  let A := (K+c17)%10+K%10
  have hw17 := existingSecondFourWindow17 r (P17++[K,0])
    (wordAt r 18++R18) h17'
  obtain ⟨P18,hP18⟩ := odd_window_split P17 [K,0] (lowInAt r 17) 2
  have hX18 : wordAt r 18++R18=P18++[A,q] := by
    have hh := hP18.symm.trans hw17
    change P18++oddTail [K,0] c17 2=(wordAt r 18++R18)++[4] at hh
    rw [image17 K c17 hq] at hh
    have he : (P18++[A,q])++[4]=(wordAt r 18++R18)++[4] := by
      simpa only [A,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm

  have h18' : Accept (rightFrameAtCut r 18) (P18++[A,q]) (wordAt r 19++R19) := by
    rw [←hX18]
    exact h18
  let c18 := exitCarry P18 (lowInAt r 18)
  have hc18 : c18≤1 := prefix_bound r 18 P18 [A,q] (wordAt r 19++R19) h18'
  have hA : A≤18 := h18'.1 A (by simp)
  let V := q+(A+c18)/10+A%10
  have hw18 := existingSecondFourWindow18 r (P18++[A,q])
    (wordAt r 19++R19) h18'
  obtain ⟨P19,hP19⟩ := even_window_split P18 [q] A
    (lowInAt r 18) 0 4 (highAAt r 18)
  have he18 : P19++[V,4+q]=(wordAt r 19++R19)++[5] := by
    have hh := hP19.symm.trans hw18
    change P19++evenTail [A,q] c18 0 4=(wordAt r 19++R19)++[5] at hh
    rw [image18 A q c18 hA hq hc18] at hh
    exact hh
  have hborder18 : 4+q=5 := last_cell_eq (P19++[V]) (wordAt r 19++R19)
    (4+q) 5 (by
      simpa only [List.append_assoc,List.singleton_append] using he18)
  have hq1 : q=1 := fifth_border q hborder18
  have hX19 : wordAt r 19++R19=P19++[V] := by
    have hh : (P19++[V])++[5]=(wordAt r 19++R19)++[5] := by
      simpa only [hq1,List.append_assoc,List.singleton_append,Nat.reduceAdd] using he18
    exact (List.append_cancel_right hh).symm
  have h19' : Accept (rightFrameAtCut r 19) (P19++[V]) (wordAt r 20++R20) := by
    rw [←hX19]
    exact h19
  let c19 := exitCarry P19 (lowInAt r 19)
  have hc19 : c19≤1 := prefix_bound r 19 P19 [V] (wordAt r 20++R20) h19'
  let T := (V+c19)%10+V%10
  have hw19 := window19 r (P19++[V]) (wordAt r 20++R20) h19'
  obtain ⟨P20,hP20⟩ := odd_window_split P19 [V] (lowInAt r 19) 5
  have he19 : P20++[T,10+(V+c19)/10]=(wordAt r 20++R20)++[10] := by
    have hh := hP20.symm.trans hw19
    change P20++oddTail [V] c19 5=(wordAt r 20++R20)++[10] at hh
    rw [image19 V c19] at hh
    exact hh
  have hborder19 : 10+(V+c19)/10=10 :=
    last_cell_eq (P20++[T]) (wordAt r 20++R20)
      (10+(V+c19)/10) 10 (by
        simpa only [List.append_assoc,List.singleton_append] using he19)
  have hq19 : (V+c19)/10=0 := tenth_border ((V+c19)/10) hborder19
  have hT : T=2*V+c19 := zero_reset_sum V c19 hq19
  have hX20 : wordAt r 20++R20=P20++[T] := by
    have hh : (P20++[T])++[10]=(wordAt r 20++R20)++[10] := by
      simpa only [hq19,Nat.add_zero,List.append_assoc,List.singleton_append] using he19
    exact (List.append_cancel_right hh).symm
  have h20' : Accept (rightFrameAtCut r 20) (P20++[T]) (wordAt r 21++R21) := by
    rw [←hX20]
    exact h20
  let c20 := exitCarry P20 (lowInAt r 20)
  have hc20 : c20≤1 := prefix_bound r 20 P20 [T] (wordAt r 21++R21) h20'
  have hTb : T≤18 := h20'.1 T (by simp)
  have hw20 := window20 r (P20++[T]) (wordAt r 21++R21) h20'
  obtain ⟨P21,hP21⟩ := even_window_split P20 [] T
    (lowInAt r 20) 1 0 (highAAt r 20)
  have he20 : P21++[(T+c20)/10+(T+1)%10]=(wordAt r 21++R21)++[5] := by
    have hh := hP21.symm.trans (by simpa only [Nat.zero_add] using hw20)
    change P21++evenTail [T] c20 1 0=(wordAt r 21++R21)++[5] at hh
    rw [image20 T c20] at hh
    exact hh
  have hlast20 : (T+c20)/10+(T+1)%10=5 :=
    last_cell_eq P21 (wordAt r 21++R21) ((T+c20)/10+(T+1)%10) 5 he20
  have hToptions := twentieth_options T c20 hTb hc20 hlast20
  have htwice : 2*V+c19=4 ∨ 2*V+c19=13 := by
    simpa only [hT] using hToptions
  have hVoptions := nineteenth_options V c19 hc19 htwice
  have hV26 : V=2 ∨ V=6 :=
    hVoptions.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1)
  have hVformula : 1+(A+c18)/10+A%10=2 ∨ 1+(A+c18)/10+A%10=6 := by
    simpa only [V,hq1] using hV26
  have hAoptions := eighteenth_inverse A c18 hA hc18 hVformula
  have hHoptions := seventeenth_inverse H c17 hH hc17 hq1 hAoptions
  have haoptions := fifteenth_inverse a c15 ha hc15 hq15 hHoptions
  exact ⟨haoptions,P19,V,hX19,hVoptions⟩

#print axioms phase15_four_prefix_options
end NeutralNineCap.EightBulkSecondCropFourPrefix
