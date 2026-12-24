import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! A physical tail obstruction from phase12 through20, across the
second real crop. All inlet values are actual prefix exits. -/
namespace NeutralNineCap.EightBulkThirteenClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingThirteenClosingLocalFrame" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorMiddle
    `NeutralNineCap.EightBulkCorridorMiddle.local_frame))
macro "existingThirteenClosingLocalPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorMiddle
    `NeutralNineCap.EightBulkCorridorMiddle.local_ports))
macro "existingThirteenClosingWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingThirteenClosingWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingThirteenClosingWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

private theorem window13 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 13) X Z) :
    window X (lowInAt r 13) 0 [2+exitCarry X (lowInAt r 13)] [] [2]=Z++[4] := by
  have h' : Accept (rightFrameAtCut (r+7) 17) X Z := by
    rw [←existingThirteenClosingLocalFrame r 13 (Or.inr (Or.inl rfl))]
    exact h
  have hl := (existingThirteenClosingLocalPorts r 13 ⟨by decide,by decide⟩).1
  simpa only [←hl] using existingThirteenClosingWindow17 (r+7) X Z h'

private theorem window14 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 14) X Z) :
    window X (lowInAt r 14) 0 [4+exitCarry X (lowInAt r 14)]
      [highAAt r 14] []=Z++[5] := by
  have h' : Accept (rightFrameAtCut (r+7) 18) X Z := by
    rw [←existingThirteenClosingLocalFrame r 14 (Or.inr (Or.inr rfl))]
    exact h
  have hl := (existingThirteenClosingLocalPorts r 14 ⟨by decide,by decide⟩).1
  have hh := (existingThirteenClosingLocalPorts r 14 ⟨by decide,by decide⟩).2
  simpa only [←hl,←hh] using existingThirteenClosingWindow18 (r+7) X Z h'

private def oddFrame (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩
private def evenFrame (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[5]⟩

private theorem window19 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 19) X Z) :
    window X (lowInAt r 19) 0 [5+exitCarry X (lowInAt r 19)] [] [5]=Z++[10] := by
  have he : (1+(r+1))%8=(2+r)%8 := by omega
  have hl : lowInAt (r+1) 9=lowInAt r 19 := by
    simp only [lowInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have h' : Accept (rightFrameAtCut (r+1) 9) X Z := by
    change Accept (oddFrame (lowInAt (r+1) 9)) X Z
    change Accept (oddFrame (lowInAt r 19)) X Z at h
    rw [hl]
    exact h
  simpa only [hl] using existingCorridorAdvanceWindow9 (r+1) X Z h'

private theorem window20 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 20) X Z) :
    window X (lowInAt r 20) 1 [exitCarry X (lowInAt r 20)]
      [highAAt r 20] []=Z++[5] := by
  have he : (1+(r+1))%8=(2+r)%8 := by omega
  have hl : lowInAt (r+1) 10=lowInAt r 20 := by
    simp only [lowInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have hw : wordAt (r+1) 10=wordAt r 20 := by
    simp only [wordAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have hi : highInAt (r+1) 10=highInAt r 20 := by
    simp only [highInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have hh : highAAt (r+1) 10=highAAt r 20 := by
    simp only [highAAt,hw,hi]
  have h' : Accept (rightFrameAtCut (r+1) 10) X Z := by
    change Accept (evenFrame (lowInAt (r+1) 10) (highAAt (r+1) 10)) X Z
    change Accept (evenFrame (lowInAt r 20) (highAAt r 20)) X Z at h
    rw [hl,hh]
    exact h
  simpa only [hl,hh] using existingCorridorMiddleWindow10 (r+1) X Z h'

private theorem even_twelve (c : Nat) (hc : c≤1) :
    evenTail [18,4,10] c 1 0=[13,5,2] := by
  have hd : (18+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]

private theorem odd_thirteen (c : Nat) (hc : c≤1) :
    oddTail [13,5] c 2=[6+c,11,4] := by
  have hd : (13+c)/10=1 := by omega
  have hm : (13+c)%10=3+c := by omega
  have hs : 3+c+3=6+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hs]

private theorem even_fourteen (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [6+c,11] e 0 4=[8+c,6,5] := by
  have hd : (6+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+c+1)%10=7+c := by
    rw [Nat.mod_eq_of_lt (show 6+c+1<10 by omega)]
    omega
  have hs : 1+(7+c)=8+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hs]

private theorem aligned_fifteen :
    NeutralRunInverse.aligned [9,6] 1 0=[9,13] := by decide

private theorem even_sixteen (c : Nat) (hc : c≤1) :
    evenTail [9,13,10] c 1 0=[3+c,5,2] := by
  have hd : (9+c)/10=c := by omega
  have hm : (13+c)%10=3+c := by omega
  have hd' : (13+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd']

private theorem odd_seventeen (c e : Nat) (hc : c≤1) (he : e≤1) :
    oddTail [3+c,5] e 2=[6+2*c+e,10,4] := by
  have hm : (3+c+e)%10=3+c+e := Nat.mod_eq_of_lt (by omega)
  have hd : (3+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  have hs : 3+c+e+(3+c)=6+2*c+e := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',hs]

private theorem even_eighteen (b c : Nat) (hb : 6≤b ∧ b≤9) (hc : c≤1) :
    evenTail [b,10] c 0 4=[(b+c)/10+(b+1)%10,5] := by
  have hq : (b+c)/10≤1 := by omega
  have hm : (10+(b+c)/10)%10=(b+c)/10 := by omega
  have hd : (10+(b+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem late_scalar_contradiction (b c y d z e : Nat)
    (hb : 6≤b ∧ b≤9) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hy : y=(b+c)/10+(b+1)%10) (hz : z=2*y+d) (hz18 : z≤18)
    (hterminal : (z+e)/10+(z+1)%10=5) : False := by
  by_cases hb9 : b=9
  · have hm : (b+1)%10=0 := by omega
    have hq : (b+c)/10≤1 := by omega
    have hz3 : z≤3 := by omega
    have hzd : (z+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hzm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have hb8 : b≤8 := by omega
    have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
    have hq : (b+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hz14 : 14≤z := by omega
    have hzd : (z+e)/10=1 := by omega
    have hzm : (z+1)%10=z-9 := by omega
    omega

private theorem two_bits_forced (c d : Nat) (hc : c≤1) (hd : d≤1)
    (hq : (8+c+d)/10=1) : c=1 ∧ d=1 := by omega

private theorem small_sixteen_output (c d : Nat) (hc : c≤1) (hd : d≤1) :
    6≤6+2*c+d ∧ 6+2*c+d≤9 := by omega

private theorem ten_cancel (q : Nat) (h : 10+q=10) : q=0 := by omega

private theorem zero_quotient_mods (a c : Nat) (h : (a+c)/10=0) :
    (a+c)%10=a+c ∧ a%10=a := by
  have hlt : a+c<10 := by omega
  exact ⟨Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (by omega)⟩

private theorem double_sum (a c : Nat) : a+c+a=2*a+c := by omega

private theorem phase_sixteen_bad_suffix (r : Nat) (R : Nat → List Nat)
    (P : List Nat)
    (hsource : wordAt r 16++R 16=P++[9,13,10])
    (hsteps : ∀ t, 16≤t → t≤20 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h18 := hsteps 18 (by decide) (by decide)
  have h19 := hsteps 19 (by decide) (by decide)
  have h20 := hsteps 20 (by decide) (by decide)
  change X 16=P++[9,13,10] at hsource
  let c16 := exitCarry P (lowInAt r 16)
  have hc16 : c16≤1 := exit_bound P (lowInAt r 16) (lowInAt_le r 16) (by
    intro a ha
    apply h16.1 a
    rw [hsource]
    exact List.mem_append_left [9,13,10] ha)
  have hw16 := existingThirteenClosingWindow16 r (X 16) (X 17) h16
  rw [hsource] at hw16
  obtain ⟨P17,hP17⟩ := even_window_split P [13,10] 9
    (lowInAt r 16) 1 0 (highAAt r 16)
  have hs17 : X 17=P17++[3+c16,5] := by
    have he := hP17.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change P17++evenTail [9,13,10] c16 1 0=X 17++[2] at he
    rw [even_sixteen c16 hc16] at he
    have hh : (P17++[3+c16,5])++[2]=X 17++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c17 := exitCarry P17 (lowInAt r 17)
  have hc17 : c17≤1 := exit_bound P17 (lowInAt r 17) (lowInAt_le r 17) (by
    intro a ha
    apply h17.1 a
    rw [hs17]
    exact List.mem_append_left [3+c16,5] ha)
  let b := 6+2*c16+c17
  have hb : 6≤b ∧ b≤9 := small_sixteen_output c16 c17 hc16 hc17
  have hw17 := existingThirteenClosingWindow17 r (X 17) (X 18) h17
  rw [hs17] at hw17
  obtain ⟨P18,hP18⟩ := odd_window_split P17 [3+c16,5] (lowInAt r 17) 2
  have hs18 : X 18=P18++[b,10] := by
    have he := hP18.symm.trans hw17
    change P18++oddTail [3+c16,5] c17 2=X 18++[4] at he
    rw [odd_seventeen c16 c17 hc16 hc17] at he
    have hh : (P18++[b,10])++[4]=X 18++[4] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c18 := exitCarry P18 (lowInAt r 18)
  have hc18 : c18≤1 := exit_bound P18 (lowInAt r 18) (lowInAt_le r 18) (by
    intro a ha
    apply h18.1 a
    rw [hs18]
    exact List.mem_append_left [b,10] ha)
  let y := (b+c18)/10+(b+1)%10
  have hw18 := existingThirteenClosingWindow18 r (X 18) (X 19) h18
  rw [hs18] at hw18
  obtain ⟨P19,hP19⟩ := even_window_split P18 [10] b
    (lowInAt r 18) 0 4 (highAAt r 18)
  have hs19 : X 19=P19++[y] := by
    have he := hP19.symm.trans hw18
    change P19++evenTail [b,10] c18 0 4=X 19++[5] at he
    rw [even_eighteen b c18 hb hc18] at he
    have hh : (P19++[y])++[5]=X 19++[5] := by
      simpa only [y,List.append_assoc,List.singleton_append] using he
    exact (List.append_cancel_right hh).symm
  let c19 := exitCarry P19 (lowInAt r 19)
  have hc19 : c19≤1 := exit_bound P19 (lowInAt r 19) (lowInAt_le r 19) (by
    intro a ha
    apply h19.1 a
    rw [hs19]
    exact List.mem_append_left [y] ha)
  have hw19 := window19 r (X 19) (X 20) h19
  rw [hs19] at hw19
  obtain ⟨P20,hP20⟩ := odd_window_split P19 [y] (lowInAt r 19) 5
  have he19 : P20++[(y+c19)%10+y%10,10+(y+c19)/10]=X 20++[10] := by
    have he := hP20.symm.trans hw19
    change P20++oddTail [y] c19 5=X 20++[10] at he
    exact he
  have hq19 : (y+c19)/10=0 := by
    have hcat : (P20++[(y+c19)%10+y%10])++[10+(y+c19)/10]=X 20++[10] := by
      simpa only [List.append_assoc,List.singleton_append] using he19
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hcat
    have hlast : 10+(y+c19)/10=10 := by
      simpa only [List.getLastD_concat] using hl
    exact ten_cancel ((y+c19)/10) hlast
  have hm : (y+c19)%10=y+c19 := (zero_quotient_mods y c19 hq19).1
  have hm' : y%10=y := (zero_quotient_mods y c19 hq19).2
  let z := 2*y+c19
  have hsum : y+c19+y=z := double_sum y c19
  have hs20 : X 20=P20++[z] := by
    have hcat : (P20++[z])++[10]=X 20++[10] := by
      simpa only [hq19,hm,hm',hsum,Nat.add_zero,List.append_assoc,List.singleton_append] using he19
    exact (List.append_cancel_right hcat).symm
  have hz18 : z≤18 := h20.1 z (by rw [hs20]; simp)
  let c20 := exitCarry P20 (lowInAt r 20)
  have hc20 : c20≤1 := exit_bound P20 (lowInAt r 20) (lowInAt_le r 20) (by
    intro a ha
    apply h20.1 a
    rw [hs20]
    exact List.mem_append_left [z] ha)
  have hw20 := window20 r (X 20) (X 21) h20
  rw [hs20] at hw20
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw20
  have hterminal : (z+c20)/10+(z+1)%10=5 := by
    simpa only [existingEightOuterRawLast,Nat.zero_add,List.getLastD_concat,
      exit_append,exitCarry,c20] using hlast
  exact late_scalar_contradiction b c18 y c19 z c20 hb hc18 hc19 hc20 rfl rfl hz18 hterminal

/-- The complete actual phase12 suffix[18,4,10] is incompatible with
the physical edges12 through20 at any spatial cut or free-cap width. -/
theorem phase_twelve_eighteen_four_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hsource : wordAt r 12++R 12=P++[18,4,10])
    (hsteps : ∀ t, 12≤t → t≤20 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have h15 := hsteps 15 (by decide) (by decide)
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h18 := hsteps 18 (by decide) (by decide)
  change X 12=P++[18,4,10] at hsource
  let c12 := exitCarry P (lowInAt r 12)
  have hc12 : c12≤1 := exit_bound P (lowInAt r 12) (lowInAt_le r 12) (by
    intro a ha
    apply h12.1 a
    rw [hsource]
    exact List.mem_append_left [18,4,10] ha)
  have hw12 := existingCorridorMiddleWindow12 r (X 12) (X 13) h12
  rw [hsource] at hw12
  obtain ⟨P13,hP13⟩ := even_window_split P [4,10] 18
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hs13 : X 13=P13++[13,5] := by
    have he := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [18,4,10] c12 1 0=X 13++[2] at he
    rw [even_twelve c12 hc12] at he
    have hh : (P13++[13,5])++[2]=X 13++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := exit_bound P13 (lowInAt r 13) (lowInAt_le r 13) (by
    intro a ha
    apply h13.1 a
    rw [hs13]
    exact List.mem_append_left [13,5] ha)
  have hw13 := window13 r (X 13) (X 14) h13
  rw [hs13] at hw13
  obtain ⟨P14,hP14⟩ := odd_window_split P13 [13,5] (lowInAt r 13) 2
  have hs14 : X 14=P14++[6+c13,11] := by
    have he := hP14.symm.trans hw13
    change P14++oddTail [13,5] c13 2=X 14++[4] at he
    rw [odd_thirteen c13 hc13] at he
    have hh : (P14++[6+c13,11])++[4]=X 14++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := exit_bound P14 (lowInAt r 14) (lowInAt_le r 14) (by
    intro a ha
    apply h14.1 a
    rw [hs14]
    exact List.mem_append_left [6+c13,11] ha)
  have hw14 := window14 r (X 14) (X 15) h14
  rw [hs14] at hw14
  obtain ⟨P15,hP15⟩ := even_window_split P14 [11] (6+c13)
    (lowInAt r 14) 0 4 (highAAt r 14)
  have hs15 : X 15=P15++[8+c13,6] := by
    have he := hP15.symm.trans hw14
    change P15++evenTail [6+c13,11] c14 0 4=X 15++[5] at he
    rw [even_fourteen c13 c14 hc13 hc14] at he
    have hh : (P15++[8+c13,6])++[5]=X 15++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c15 := exitCarry P15 (lowInAt r 15)
  have hc15 : c15≤1 := exit_bound P15 (lowInAt r 15) (lowInAt_le r 15) (by
    intro a ha
    apply h15.1 a
    rw [hs15]
    exact List.mem_append_left [8+c13,6] ha)
  have hs15cat : wordAt r 15++R 15=(P15++[8+c13])++[6] := by
    simpa only [List.append_assoc,List.singleton_append] using hs15
  have ht15 := EightBulkSecondCropPredecessor.second_crop_source_terminal r
    (R 15) (R 16) (R 17) (R 18) (R 19) (P15++[8+c13]) 6 hs15cat
    h15 h16 h17 h18
  have hp15 : exitCarry (P15++[8+c13]) (lowInAt r 15)=1 := by
    rcases ht15 with h2|h4|h6
    · exact False.elim ((by decide : (6:Nat)≠2) h2.1)
    · exact False.elim ((by decide : (6:Nat)≠4) h4.1)
    · exact h6.2
  have hq15 : (8+c13+c15)/10=1 := by
    rw [exit_append] at hp15
    simpa only [exitCarry,c15] using hp15
  obtain ⟨hc131,hc151⟩ := two_bits_forced c13 c15 hc13 hc15 hq15
  have hs15' : X 15=P15++[9,6] := by
    simpa only [hc131,Nat.reduceAdd] using hs15
  have hcrop := (EightBulkOuterCrops.crop15_rule r
    (R 15) (R 16) (R 17) h15 h16).2.2.2
  rw [hs15',aligned_append] at hcrop
  change (NeutralRunInverse.aligned P15 (lowInAt r 15) 0++
    NeutralRunInverse.aligned [9,6] c15 0)++[10]=[vPrevAt r 15]++X 16 at hcrop
  rw [hc151,aligned_fifteen] at hcrop
  have hex16 : ∃ P16, X 16=P16++[9,13,10] := by
    cases hp : NeutralRunInverse.aligned P15 (lowInAt r 15) 0 with
    | nil =>
        rw [hp] at hcrop
        have hl := congrArg List.length hcrop
        simp only [X,List.length_append,List.length_cons,List.length_nil,
          wordAt_length] at hl
        omega
    | cons v P16 =>
        rw [hp] at hcrop
        refine ⟨P16,?_⟩
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
  obtain ⟨P16,hs16⟩ := hex16
  exact phase_sixteen_bad_suffix r R P16 hs16
    (fun t ht0 ht1 => hsteps t (Nat.le_trans (by decide : 12≤16) ht0) ht1)

#print axioms phase_twelve_eighteen_four_impossible
end NeutralNineCap.EightBulkThirteenClosing
