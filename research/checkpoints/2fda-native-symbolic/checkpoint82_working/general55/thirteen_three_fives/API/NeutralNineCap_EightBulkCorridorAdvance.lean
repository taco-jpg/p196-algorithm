import P196.NeutralNineCap.EightBulkFiveTailCorridor
import P196.NeutralNineCap.EightBulkSecondCropPredecessor

/-! Advance the surviving five-tail corridor across its first actual crop.
All carries belong to displayed actual prefixes. The complete return also
supplies the second-crop constraints. No finite table or independent carry
stream is introduced, and no complete-return witness is asserted.
-/
namespace NeutralNineCap.EightBulkCorridorAdvance

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingCorridorAdvanceWindow8" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkOuterTail
    `NeutralNineCap.EightBulkOuterTail.after8_window))
macro "existingCorridorAdvanceWindow9" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkAfterCropTail
    `NeutralNineCap.EightBulkAfterCropTail.window9))
macro "existingCorridorAdvanceFields10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkAfterCropTail
    `NeutralNineCap.EightBulkAfterCropTail.fields10))

private def evenFrame (l j border : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[border]⟩

private theorem terminal_two_options (z e : Nat) (hz : z≤18) (he : e≤1)
    (h : (z+e)/10+(z+1)%10=2) : z=1 ∨ z=10 := by
  by_cases hz9 : z=9
  · have hm : (z+1)%10=0 := by omega
    have hd : (z+e)/10≤1 := by omega
    omega
  · by_cases hzl : z<9
    · have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      have hd : (z+e)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · have hm : (z+1)%10=z-9 := by omega
      have hd : (z+e)/10=1 := by omega
      exact Or.inr (by omega)

private theorem phase10_input_one (u c b d : Nat)
    (hu : u≤9) (hc : c≤1) (hd : d≤1)
    (hb : b=3+(u+c)/10+(u+1)%10)
    (ht : 2*b+d=1 ∨ 2*b+d=10) : u=1 := by
  have hb3 : 3≤b := by omega
  have hb5 : b=5 := by rcases ht with ht|ht <;> omega
  rw [hb] at hb5
  by_cases hu9 : u=9
  · have hm : (u+1)%10=0 := by omega
    have hq : (u+c)/10≤1 := by omega
    omega
  · have hq : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem phase9_output_le (z f : Nat) (hz : z≤14) (hf : f≤1)
    (hq : (z+f)/10=1) : (z+f)%10+z%10≤9 := by
  by_cases hzl : z<10
  · have hz9 : z=9 := by omega
    have hf1 : f=1 := by omega
    rw [hz9,hf1] <;> decide
  · have hm : z%10=z-10 := by omega
    have hm' : (z+f)%10=z+f-10 := by omega
    omega

private theorem phase9_one_options (z f : Nat) (hz : z≤14) (hf : f≤1)
    (hq : (z+f)/10=1) (hu : (z+f)%10+z%10=1) :
    z=10 ∧ f=1 := by
  by_cases hzl : z<10
  · have hz9 : z=9 := by omega
    have hf1 : f=1 := by omega
    rw [hz9,hf1] at hu
    omega
  · have hm : z%10=z-10 := by omega
    have hm' : (z+f)%10=z+f-10 := by omega
    omega

private theorem phase8_input_options (y c : Nat) (hy : y≤18) (hc : c≤1)
    (h : 4+(y+c)/10+(y+1)%10=10) : y=5 ∨ y=14 := by
  by_cases hy9 : y=9
  · have hm : (y+1)%10=0 := by omega
    have hq : (y+c)/10≤1 := by omega
    omega
  · by_cases hylo : y<9
    · have hm : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (y+c)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · have hm : (y+1)%10=y-9 := by omega
      have hq : (y+c)/10=1 := by omega
      exact Or.inr (by omega)

private theorem terminal_thirteen_carry (q : Nat)
    (h : 12+q=4 ∨ 12+q=13) : q=1 := by
  rcases h with h|h <;> omega

private theorem window10 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 10) X Z) :
    window X (lowInAt r 10) 1 [exitCarry X (lowInAt r 10)]
      [highAAt r 10] []=Z++[5] := by
  change Accept (evenFrame (lowInAt r 10) (highAAt r 10) 5) X Z at h
  have hb := exit_bound X (lowInAt r 10) (lowInAt_le r 10) h.1
  have he : exitCarry X (lowInAt r 10)=0 ∨ exitCarry X (lowInAt r 10)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,evenFrame,he] using h.2.2.1

private theorem window11 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 11) X Z) :
    window X (lowInAt r 11) 0 [5+exitCarry X (lowInAt r 11)] [] [5]=Z++[10] := by
  change Accept (rightFrameAtCut r 9) X Z at h
  exact existingCorridorAdvanceWindow9 r X Z h

private theorem window12 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 12) X Z) :
    window X (lowInAt r 12) 1 [exitCarry X (lowInAt r 12)]
      [highAAt r 12] []=Z++[2] := by
  change Accept (evenFrame (lowInAt r 12) (highAAt r 12) 2) X Z at h
  have hb := exit_bound X (lowInAt r 12) (lowInAt_le r 12) h.1
  have he : exitCarry X (lowInAt r 12)=0 ∨ exitCarry X (lowInAt r 12)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,evenFrame,he] using h.2.2.1

private theorem even8_tail (y c : Nat) (hy : y≤18) (hc : c≤1) :
    evenTail [y,14,10] c 0 4=[4+(y+c)/10+(y+1)%10,6,5] := by
  have hq : (y+c)/10≤1 := by omega
  have hm : (14+(y+c)/10)%10=4+(y+c)/10 := by omega
  have hd : (14+(y+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd9_tail (z c : Nat) (hz : z≤18) (hc : c≤1) :
    oddTail [z,6] c 5=[(z+c)%10+z%10,12+(z+c)/10,10] := by
  have hq : (z+c)/10≤1 := by omega
  have hm : (6+(z+c)/10)%10=6+(z+c)/10 := by omega
  have hd : (6+(z+c)/10)/10=0 := by omega
  have hs : (6+(z+c)/10)+6=12+(z+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hs]

private theorem even10_tail (u c : Nat) (hu : u≤9) (hc : c≤1) :
    evenTail [u,13] c 1 0=[3+(u+c)/10+(u+1)%10,5] := by
  have hq : (u+c)/10≤1 := by omega
  have hm : (13+(u+c)/10)%10=3+(u+c)/10 := by omega
  have hd : (13+(u+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem phase10_small_thirteen (r : Nat) (P : List Nat) (u : Nat)
    (hu : u≤9) (X11 X12 X13 : List Nat)
    (h10 : Accept (rightFrameAtCut r 10) (P++[u,13]) X11)
    (h11 : Accept (rightFrameAtCut r 11) X11 X12)
    (h12 : Accept (rightFrameAtCut r 12) X12 X13) : u=1 := by
  let c := exitCarry P (lowInAt r 10)
  have hc : c≤1 := exit_bound P (lowInAt r 10) (lowInAt_le r 10)
    (fun a ha => h10.1 a (List.mem_append_left [u,13] ha))
  let b := 3+(u+c)/10+(u+1)%10
  have hw10 := window10 r (P++[u,13]) X11 h10
  obtain ⟨W,hW⟩ := even_window_split P [13] u (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : X11=W++[b] := by
    have he := hW.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change W++evenTail [u,13] c 1 0=X11++[5] at he
    rw [even10_tail u c hu hc] at he
    have hh : (W++[b])++[5]=X11++[5] := by
      simpa only [b,List.append_assoc,List.singleton_append] using he
    exact (List.append_cancel_right hh).symm
  let d := exitCarry W (lowInAt r 11)
  have hd : d≤1 := exit_bound W (lowInAt r 11) (lowInAt_le r 11) (by
    intro a ha
    apply h11.1 a
    rw [hX11]
    exact List.mem_append_left [b] ha)
  have hw11 := window11 r X11 X12 h11
  rw [hX11] at hw11
  obtain ⟨V,hV⟩ := odd_window_split W [b] (lowInAt r 11) 5
  have he11 : V++[(b+d)%10+b%10,10+(b+d)/10]=X12++[10] := by
    have he := hV.symm.trans hw11
    change V++oddTail [b] d 5=X12++[10] at he
    simpa [oddTail,NeutralRunInverse.aligned,digits,exitCarry] using he
  have hlast : 10+(b+d)/10=10 := by
    have hcat : (V++[(b+d)%10+b%10])++[10+(b+d)/10]=X12++[10] := by
      simpa only [List.append_assoc,List.singleton_append] using he11
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hcat
  have hbd : b+d<10 := by omega
  have hb : b<10 := by omega
  have hz : (b+d)%10+b%10=2*b+d := by
    rw [Nat.mod_eq_of_lt hbd,Nat.mod_eq_of_lt hb]
    omega
  have hX12 : X12=V++[2*b+d] := by
    rw [hz,hlast] at he11
    have hh : (V++[2*b+d])++[10]=X12++[10] := by
      simpa only [List.append_assoc,List.singleton_append] using he11
    exact (List.append_cancel_right hh).symm
  let e := exitCarry V (lowInAt r 12)
  have he : e≤1 := exit_bound V (lowInAt r 12) (lowInAt_le r 12) (by
    intro a ha
    apply h12.1 a
    rw [hX12]
    exact List.mem_append_left [2*b+d] ha)
  have hv : 2*b+d≤18 := h12.1 (2*b+d) (by rw [hX12]; simp)
  have hw12 := window12 r X12 X13 h12
  rw [hX12] at hw12
  have hterminal : (2*b+d+e)/10+(2*b+d+1)%10=2 := by
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hw12
    simpa only [existingEightOuterRawLast,Nat.zero_add,List.getLastD_concat,
      exit_append,exitCarry,e] using hl
  have ht : 2*b+d=1 ∨ 2*b+d=10 :=
    terminal_two_options (2*b+d) e hv he hterminal
  exact phase10_input_one u c b d hu hc hd rfl ht

/-- The same actual prefix at phase9 has carry1. The phase10 suffix
is fixed using edges10 through12, rather than an assumed terminal table. -/
private theorem phase8_fourteen_chain (r : Nat) (P : List Nat) (y : Nat)
    (X9 X10 X11 X12 X13 : List Nat)
    (h8 : Accept (rightFrameAtCut r 8) (P++[y,14,10]) X9)
    (h9 : Accept (rightFrameAtCut r 9) X9 X10)
    (h10 : Accept (rightFrameAtCut r 10) X10 X11)
    (h11 : Accept (rightFrameAtCut r 11) X11 X12)
    (h12 : Accept (rightFrameAtCut r 12) X12 X13) :
    (y=5 ∨ y=14) ∧
      ∃ P9 P10, X9=P9++[10,6] ∧
        exitCarry P9 (lowInAt r 9)=1 ∧ X10=P10++[1,13] := by
  have hy : y≤18 := h8.1 y (by simp)
  let c := exitCarry P (lowInAt r 8)
  have hc : c≤1 := exit_bound P (lowInAt r 8) (lowInAt_le r 8)
    (fun a ha => h8.1 a (List.mem_append_left [y,14,10] ha))
  let z := 4+(y+c)/10+(y+1)%10
  have hz14 : z≤14 := by dsimp only [z]; omega
  have hw8 := existingCorridorAdvanceWindow8 r (P++[y,14,10]) X9 h8
  obtain ⟨P9,hP9⟩ := even_window_split P [14,10] y (lowInAt r 8) 0 4 (highAAt r 8)
  have hX9 : X9=P9++[z,6] := by
    have he := hP9.symm.trans hw8
    change P9++evenTail [y,14,10] c 0 4=X9++[5] at he
    rw [even8_tail y c hy hc] at he
    have hh : (P9++[z,6])++[5]=X9++[5] := by
      simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let f := exitCarry P9 (lowInAt r 9)
  have hf : f≤1 := exit_bound P9 (lowInAt r 9) (lowInAt_le r 9) (by
    intro a ha
    apply h9.1 a
    rw [hX9]
    exact List.mem_append_left [z,6] ha)
  let q := (z+f)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let u := (z+f)%10+z%10
  have hw9 := existingCorridorAdvanceWindow9 r X9 X10 h9
  rw [hX9] at hw9
  obtain ⟨P10,hP10⟩ := odd_window_split P9 [z,6] (lowInAt r 9) 5
  have hX10 : X10=P10++[u,12+q] := by
    have he := hP10.symm.trans hw9
    change P10++oddTail [z,6] f 5=X10++[10] at he
    rw [odd9_tail z f (by omega) hf] at he
    have hh : (P10++[u,12+q])++[10]=X10++[10] := by
      simpa only [u,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hterminal := TerminalRightEnd.last_coefficient (rightFrameAtCut r 10)
    (highAAt r 10) (highAAt r 10) (existingCorridorAdvanceFields10 r)
    (P10++[u]) X11 (12+q) (by
      have hs : X10=(P10++[u])++[12+q] := by
        simpa only [List.append_assoc,List.singleton_append] using hX10
      rw [←hs]
      exact h10)
  have hq1 : q=1 := terminal_thirteen_carry q hterminal
  have hu9 : u≤9 := phase9_output_le z f hz14 hf hq1
  have hX10' : X10=P10++[u,13] := by
    simpa only [hq1,Nat.reduceAdd] using hX10
  have hu1 : u=1 := phase10_small_thirteen r P10 u hu9 X11 X12 X13
    (by rw [←hX10']; exact h10) h11 h12
  have hzpair := phase9_one_options z f hz14 hf hq1 hu1
  have hz10 : z=10 := hzpair.1
  have hf1 : f=1 := hzpair.2
  have hyopt : y=5 ∨ y=14 := phase8_input_options y c hy hc hz10
  refine ⟨hyopt,P9,P10,?_,hf1,?_⟩
  · simpa only [hz10] using hX9
  · simpa only [hu1] using hX10'

/-- Extend the surviving source-seven branch with its real preceding
coefficient and carry. The eight-cell collar ensures that the actual
discarded crop coefficient lies before the displayed two-cell suffix. -/
theorem first_crop_seven_extension (r : Nat)
    (R7 R8 R9 R10 R11 R12 R13 Q7 : List Nat)
    (hroot : wordAt r 7++R7=Q7++[7])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13)) :
    ∃ P a P8 P9 P10,
      wordAt r 7++R7=P++[a,7] ∧
      ((a=2 ∧ exitCarry P (lowInAt r 7)=1) ∨
       (a=7 ∧ exitCarry P (lowInAt r 7)=0)) ∧
      wordAt r 8++R8=P8++[2*a+exitCarry P (lowInAt r 7),14,10] ∧
      wordAt r 9++R9=P9++[10,6] ∧
      exitCarry P9 (lowInAt r 9)=1 ∧
      wordAt r 10++R10=P10++[1,13] := by
  have hc7 := EightBulkCropPredecessor.first_crop_source_terminal r
    R7 R8 R9 R10 R11 Q7 7 hroot h7 h8 h9 h10
  have hQ7carry : exitCarry Q7 (lowInAt r 7)=0 := by
    rcases hc7 with h0|h2|h5|h7
    all_goals omega
  have hQne : Q7≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q7 with hz|⟨P,a,hP⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP
    have hsource : wordAt r 7++R7=P++[a,7] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    let c := exitCarry P (lowInAt r 7)
    have hc : c≤1 := exit_bound P (lowInAt r 7) (lowInAt_le r 7)
      (fun x hx => h7.1 x (by rw [hsource]; exact List.mem_append_left [a,7] hx))
    have hcarry : (a+c)/10=0 := by
      rw [hP,exit_append] at hQ7carry
      simpa only [exitCarry,c] using hQ7carry
    have hac : a+c<10 := by omega
    have ha : a<10 := by omega
    have hda : a/10=0 := by omega
    have hma : a%10=a := Nat.mod_eq_of_lt ha
    have hmac : (a+c)%10=a+c := Nat.mod_eq_of_lt hac
    have ho := EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8
    have hcrop := ho.2.2.2
    rw [hsource,aligned_append] at hcrop
    change (NeutralRunInverse.aligned P (lowInAt r 7) (a/10)++
      [(a+c)%10+a%10,(7+(a+c)/10)%10+7])++[10]=
        [vPrevAt r 7]++(wordAt r 8++R8) at hcrop
    rw [hda,hcarry,hma,hmac] at hcrop
    have hsum : a+c+a=2*a+c := by omega
    simp only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd,hsum] at hcrop
    cases hw : NeutralRunInverse.aligned P (lowInAt r 7) 0 with
    | nil =>
        rw [hw] at hcrop
        have hl := congrArg List.length hcrop
        simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
        omega
    | cons v P8 =>
        rw [hw] at hcrop
        have hX8 : wordAt r 8++R8=P8++[2*a+c,14,10] := by
          have hh := congrArg List.tail hcrop
          simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
        have h8' : Accept (rightFrameAtCut r 8) (P8++[2*a+c,14,10])
            (wordAt r 9++R9) := by rw [←hX8]; exact h8
        obtain ⟨hy,P9,P10,hX9,hc9,hX10⟩ := phase8_fourteen_chain r P8
          (2*a+c) (wordAt r 9++R9) (wordAt r 10++R10)
          (wordAt r 11++R11) (wordAt r 12++R12) (wordAt r 13++R13)
          h8' h9 h10 h11 h12
        have hopts : (a=2 ∧ c=1) ∨ (a=7 ∧ c=0) := by
          rcases hy with hy|hy <;> omega
        exact ⟨P,a,P8,P9,P10,hsource,hopts,hX8,hX9,hc9,hX10⟩

private theorem actual_edge (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<19) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have he := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [hm,existingEightTailWordNext] using he

/-- The same genuine return supplies the first-crop extension and the
second-crop source pairs. These are necessary branches, not a returned-cap
witness or an exclusion of the entire five-tail family. -/
theorem returning_five_tail_crop_constraints (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q : List Nat) (a0 : Nat) (hroot : word 0++R 0=Q++[a0,0,1,1,4]) :
    (∃ P a P8 P9 P10,
      word 7++R 7=P++[a,7] ∧
      ((a=2 ∧ exitCarry P (lowInAt 0 7)=1) ∨
       (a=7 ∧ exitCarry P (lowInAt 0 7)=0)) ∧
      word 8++R 8=P8++[2*a+exitCarry P (lowInAt 0 7),14,10] ∧
      word 9++R 9=P9++[10,6] ∧
      exitCarry P9 (lowInAt 0 9)=1 ∧
      word 10++R 10=P10++[1,13]) ∧
    (∃ P15 a15, word 15++R 15=P15++[a15] ∧
      ((a15=2 ∧ exitCarry P15 (lowInAt 0 15)=0) ∨
       (a15=4 ∧ exitCarry P15 (lowInAt 0 15)=1) ∨
       (a15=6 ∧ exitCarry P15 (lowInAt 0 15)=1))) := by
  have hc := EightBulkFiveTailCorridor.returning_full_five_tail_corridor k R hk h Q a0 hroot
  obtain ⟨_,_,_,_,_,_,P7,_,_,_,_,_,_,h7,_,_,_,_⟩ := hc.route
  have e7 := actual_edge k R hk h 7 (by decide)
  have e8 := actual_edge k R hk h 8 (by decide)
  have e9 := actual_edge k R hk h 9 (by decide)
  have e10 := actual_edge k R hk h 10 (by decide)
  have e11 := actual_edge k R hk h 11 (by decide)
  have e12 := actual_edge k R hk h 12 (by decide)
  have e15 := actual_edge k R hk h 15 (by decide)
  have e16 := actual_edge k R hk h 16 (by decide)
  have e17 := actual_edge k R hk h 17 (by decide)
  have e18 := actual_edge k R hk h 18 (by decide)
  constructor
  · exact first_crop_seven_extension 0 (R 7) (R 8) (R 9) (R 10)
      (R 11) (R 12) (R 13) P7 h7 e7 e8 e9 e10 e11 e12
  · have hn : wordAt 0 15++R 15≠[] := by
      intro hh
      have hl := congrArg List.length hh
      simp only [List.length_append,wordAt_length,List.length_nil] at hl
      omega
    rcases List.eq_nil_or_concat (wordAt 0 15++R 15) with hz|⟨P15,a15,hP⟩
    · exact False.elim (hn hz)
    · rw [List.concat_eq_append] at hP
      refine ⟨P15,a15,hP,?_⟩
      exact EightBulkSecondCropPredecessor.second_crop_source_terminal 0
        (R 15) (R 16) (R 17) (R 18) (R 19) P15 a15 hP e15 e16 e17 e18

#print axioms first_crop_seven_extension
#print axioms returning_five_tail_crop_constraints
end NeutralNineCap.EightBulkCorridorAdvance
